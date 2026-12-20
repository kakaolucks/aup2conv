// aup (AviUtl) -> aup2 (AviUtl2) 変換ツール  (単一ファイル / 外部クレート不要)
//
// 使い方:  aup2conv <入力.aup> [出力.aup2]
//   出力を省略すると入力と同じ場所に .aup2 を作成します。
//   変換後、必要なスクリプト/プラグイン/メディア等と未対応項目を一覧表示します。
//
// 対応: テキスト / 図形 / 標準描画・拡張描画 / クリッピング / 音声ファイル / 音声再生
//       中間点(チェーン)結合、移動モード(直線・補間・スクリプト系イージング)
// 未対応エフェクトは出力せず、レポートに「未対応」として表示します。

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::{env, fs, process};

// ---------- 低レベル ----------
fn u16le(d: &[u8], o: usize) -> u32 { u16::from_le_bytes([d[o], d[o + 1]]) as u32 }
fn u32le(d: &[u8], o: usize) -> u32 { u32::from_le_bytes([d[o], d[o + 1], d[o + 2], d[o + 3]]) }
fn i32le(d: &[u8], o: usize) -> i32 { u32le(d, o) as i32 }

fn sjis(b: &[u8]) -> String {
    let e = b.iter().position(|&c| c == 0).unwrap_or(b.len());
    encoding_rs::SHIFT_JIS.decode(&b[..e]).0.into_owned()
}

fn utf16(b: &[u8]) -> String {
    let mut v = Vec::new();
    let mut i = 0;
    while i + 1 < b.len() {
        let c = u16::from_le_bytes([b[i], b[i + 1]]);
        if c == 0 { break; }
        v.push(c);
        i += 2;
    }
    String::from_utf16_lossy(&v)
}

// ---------- aup 解凍 ----------
fn decomp(d: &[u8], mut o: usize, size: usize) -> Result<(Vec<u8>, usize), String> {
    let mut out = Vec::with_capacity(size);
    while out.len() < size {
        let b = *d.get(o).ok_or("圧縮データが途中で終わっています")?;
        o += 1;
        if b == 0 {
            if o + 3 > d.len() { return Err("圧縮データ破損".into()); }
            let n = u16le(d, o) as usize;
            o += 3;
            if o + n > d.len() { return Err("圧縮データ破損".into()); }
            out.extend_from_slice(&d[o..o + n]);
            o += n;
        } else if b < 0x80 {
            let n = b as usize;
            if o + n > d.len() { return Err("圧縮データ破損".into()); }
            out.extend_from_slice(&d[o..o + n]);
            o += n;
        } else if b == 0x80 {
            let n = u32le(d, o) as usize;
            o += 4;
            out.resize(out.len() + n, 0);
        } else {
            let n = (b & 0x7f) as usize;
            let v = d[o];
            o += 1;
            out.resize(out.len() + n, v);
        }
    }
    out.truncate(size);
    Ok((out, o))
}

fn find(d: &[u8], pat: &[u8], from: usize) -> Option<usize> {
    if d.len() < pat.len() { return None; }
    (from..=d.len() - pat.len()).find(|&i| &d[i..i + pat.len()] == pat)
}

struct Aup { sections: Vec<(String, Vec<u8>)>, head: Vec<u8> }

fn load_aup(d: &[u8]) -> Result<Aup, String> {
    if !d.starts_with(b"AviUtl ProjectFile version") { return Err("AviUtl の aup ファイルではありません".into()); }
    let foot = find(d, b"AviUtl ProjectFile version 0.18", 4).ok_or("フッターが見つかりません(aupのバージョン非対応?)")?;
    let mut o = foot + 32;
    let mut sections = Vec::new();
    while d.len() >= o + 17 && &d[o..o + 17] == b"FilterProject 0.1" {
        o += 18;
        let n = u32le(d, o) as usize; o += 4;
        let name = sjis(&d[o..o + n]); o += n;
        let size = u32le(d, o) as usize; o += 4;
        let (data, o2) = decomp(d, o, size)?;
        o = o2;
        sections.push((name, data));
    }
    Ok(Aup { sections, head: d[..foot.min(d.len())].to_vec() })
}

// ---------- 拡張編集データ ----------
const OBJ_SIZE: usize = 0x5c8;
const OBJ_BASE: usize = 0x6378; // 最初のオブジェクト位置(固定ヘッダ長)

struct Slot { id: i32, tb: usize, tn: usize, cb: usize, cn: usize, eb: usize, en: usize }
struct Obj {
    pos: usize, flag: u32, layer: u32, begin: u32, end: u32, name: String,
    leader: i32, slots: Vec<Slot>, ex_size: usize,
}

fn parse_objects(d: &[u8]) -> Result<Vec<Obj>, String> {
    if d.len() < 0x70 || &d[0..4] != b"80EE" { return Err("拡張編集データのヘッダが不正です".into()); }
    let count = u32le(d, 8) as usize;
    let objsz = u32le(d, 0x1c) as usize;
    if objsz != OBJ_SIZE { return Err(format!("未対応のオブジェクトサイズ 0x{:x}", objsz)); }
    let mut v = Vec::new();
    let mut s = OBJ_BASE;
    for _ in 0..count {
        if s + OBJ_SIZE > d.len() { return Err("オブジェクトデータが途切れています".into()); }
        let ex = u32le(d, s + 0xf4) as usize;
        let tt = u16le(d, s + 0xf0) as usize;
        let ct = u16le(d, s + 0xf2) as usize;
        let mut raw = Vec::new();
        for k in 0..12 {
            let o = s + 0x54 + 12 * k;
            let id = i32le(d, o);
            if id == -1 { break; }
            let tc = u32le(d, o + 4);
            raw.push((id, (tc & 0xffff) as usize, (tc >> 16) as usize, u32le(d, o + 8) as usize));
        }
        let mut slots = Vec::new();
        for k in 0..raw.len() {
            let (te, ce, ee) = if k + 1 < raw.len() { (raw[k + 1].1, raw[k + 1].2, raw[k + 1].3) } else { (tt, ct, ex) };
            let (id, tb, cb, eb) = raw[k];
            slots.push(Slot { id, tb, tn: te.saturating_sub(tb), cb, cn: ce.saturating_sub(cb), eb, en: ee.saturating_sub(eb) });
        }
        v.push(Obj {
            pos: s, flag: u32le(d, s), layer: u32le(d, s + 4), begin: u32le(d, s + 8), end: u32le(d, s + 12),
            name: sjis(&d[s + 0x10..s + 0x50]), leader: i32le(d, s + 0x50), slots, ex_size: ex,
        });
        s += OBJ_SIZE + ex;
    }
    Ok(v)
}

fn tra_scripts(d: &[u8]) -> Vec<String> {
    // トラックバー変化方法スクリプト表: 0x80バイトのレコード列 (先頭 0x1d78)
    let mut v = Vec::new();
    let mut o = 0x1d78;
    while o + 0x80 <= d.len() {
        let s = sjis(&d[o..o + 0x80]);
        if s.is_empty() { break; }
        v.push(s);
        o += 0x80;
    }
    v
}

// ---------- 数値/文字列整形 ----------
fn fnum(raw: i32, div: f64, dec: usize) -> String {
    let v = raw as f64 / div;
    let s = format!("{:.*}", dec, v);
    if s.starts_with("-0") && s.chars().all(|c| c == '-' || c == '0' || c == '.') { s[1..].to_string() } else { s }
}

struct TrackDef { name: &'static str, div: f64, dec: usize }
const fn td(name: &'static str, div: f64, dec: usize) -> TrackDef { TrackDef { name, div, dec } }

const BLEND: [&str; 13] = ["通常", "加算", "減算", "乗算", "スクリーン", "オーバーレイ", "比較(明)", "比較(暗)", "輝度", "色差", "陰影", "明暗", "差分"];
const SHAPES: [&str; 7] = ["背景", "円", "四角形", "三角形", "五角形", "六角形", "星型"];
const TEXT_DECO: [&str; 5] = ["標準文字", "影付き文字", "影付き文字(薄)", "縁取り文字", "縁取り文字(細)"];

fn align_name(n: u8) -> String {
    let col = ["左寄せ", "中央揃え", "右寄せ"];
    let row = ["上", "中", "下"];
    if n <= 8 { return format!("{}[{}]", col[(n % 3) as usize], row[(n / 3) as usize]); }
    if (9..=17).contains(&n) {
        let k = n - 9;
        let c = ["右", "中", "左"][(k / 3) as usize];
        let r = ["上", "中央", "下"][(k % 3) as usize];
        return format!("縦書 {}[{}]", r, c);
    }
    format!("{}", n)
}

fn color_hex(b: &[u8]) -> String { format!("{:02x}{:02x}{:02x}", b[0], b[1], b[2]) }

struct Ctx<'a> {
    d: &'a [u8],
    tra: &'a [String],
    report: &'a mut Report,
}

#[derive(Default)]
struct Report {
    unsupported: BTreeMap<String, usize>,
    scripts: BTreeMap<String, usize>,        // トラックバー変化スクリプト
    anm: BTreeMap<String, usize>,            // アニメーション効果等(スクリプト)
    custom: BTreeMap<String, usize>,         // カスタムオブジェクト
    media: BTreeMap<String, usize>,          // メディアファイル
    fonts: BTreeMap<String, usize>,
    warns: BTreeMap<String, usize>,
}
fn bump(m: &mut BTreeMap<String, usize>, k: String) { *m.entry(k).or_insert(0) += 1; }

// 1トラックぶんの文字列を作る。members: チェーンに含まれるオブジェクトの (pos, slot の tb)
fn track_str(cx: &mut Ctx, members: &[(usize, usize)], idx: usize, def: &TrackDef) -> String {
    let d = cx.d;
    let t0 = members[0].1 + idx;
    let p0 = members[0].0;
    let mode_w = u32le(d, p0 + 0x2f8 + 4 * t0);
    let l0 = i32le(d, p0 + 0xf8 + 4 * t0);
    if mode_w == 0 { return fnum(l0, def.div, def.dec); }
    let mut vals: Vec<String> = Vec::new();
    for (k, &(p, tb)) in members.iter().enumerate() {
        let t = tb + idx;
        vals.push(fnum(i32le(d, p + 0xf8 + 4 * t), def.div, def.dec));
        if k + 1 == members.len() { vals.push(fnum(i32le(d, p + 0x1f8 + 4 * t), def.div, def.dec)); }
    }
    let param = u32le(d, p0 + 0x4c0 + 4 * t0);
    let low = mode_w & 0xffff;
    let hi = (mode_w >> 16) as usize;
    let mode = if low == 0x0f {
        let name = cx.tra.get(hi).cloned().unwrap_or_else(|| format!("script{}", hi));
        bump(&mut cx.report.scripts, name.clone());
        format!("{},0|{}", name, param)
    } else {
        match low {
            1 => format!("直線移動,{}", param),
            3 => "瞬間移動,0".to_string(),
            4 => format!("直線移動,{}", 4),
            0x27 => format!("補間移動,{}", 2),
            2 | 5 | 6 | 7 | 8 => {
                bump(&mut cx.report.warns, format!("移動モード {} は変換精度未検証(直線移動で代替)", low));
                format!("直線移動,{}", param)
            }
            _ => {
                bump(&mut cx.report.warns, format!("移動モード 0x{:x} は未対応(直線移動で代替)", mode_w));
                "直線移動,0".to_string()
            }
        }
    };
    format!("{},{}", vals.join(","), mode)
}

fn check_val(cx: &Ctx, p: usize, cb: usize, i: usize) -> i32 { i32le(cx.d, p + 0x3f8 + 4 * (cb + i)) }

fn emit_filter(cx: &mut Ctx, out: &mut String, id: i32, members: &[(usize, &Slot)]) -> bool {
    let d = cx.d;
    let (p0, s0) = (members[0].0, members[0].1);
    let ms: Vec<(usize, usize)> = members.iter().map(|(p, s)| (*p, s.tb)).collect();
    let ex = p0 + OBJ_SIZE + s0.eb;
    let kv = |out: &mut String, k: &str, v: String| { let _ = writeln!(out, "{}={}", k, v); };
    match id {
        2 => {
            let _ = writeln!(out, "effect.name=音声ファイル");
            kv(out, "再生位置", track_str(cx, &ms, 0, &td("", 1000.0, 3)));
            kv(out, "再生速度", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            let path = sjis(&d[ex + 0..(ex + 260).min(d.len())]);
            let path = if path.is_empty() || path.contains('\\') || path.contains(':') { path } else { sjis(&d[ex + 4..ex + 264]) };
            bump(&mut cx.report.media, path.clone());
            kv(out, "ファイル", path);
            kv(out, "トラック", check_val(cx, p0, s0.cb, 1).to_string());
            kv(out, "ループ再生", check_val(cx, p0, s0.cb, 0).to_string());
        }
        12 => {
            let _ = writeln!(out, "effect.name=音声再生");
            kv(out, "音量", track_str(cx, &ms, 0, &td("", 10.0, 2)));
            kv(out, "左右", track_str(cx, &ms, 1, &td("", 10.0, 2)));
        }
        3 => {
            let e = &d[ex..ex + s0.en.max(0x830)];
            let _ = writeln!(out, "effect.name=テキスト");
            kv(out, "サイズ", track_str(cx, &ms, 0, &td("", 1.0, 2)));
            kv(out, "字間", fnum(e[5] as i8 as i32, 1.0, 2));
            kv(out, "行間", fnum(e[6] as i8 as i32, 1.0, 2));
            kv(out, "表示速度", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            let font = sjis(&e[0x10..0x30]);
            bump(&mut cx.report.fonts, font.clone());
            kv(out, "フォント", font);
            kv(out, "文字色", color_hex(&e[8..11]));
            kv(out, "影・縁色", color_hex(&e[12..15]));
            kv(out, "文字装飾", TEXT_DECO.get(e[0] as usize).unwrap_or(&"標準文字").to_string());
            kv(out, "文字揃え", align_name(e[4]));
            kv(out, "B", check_val(cx, p0, s0.cb, 3).to_string());
            kv(out, "I", check_val(cx, p0, s0.cb, 4).to_string());
            let text = utf16(&e[0x30..0x830]).replace("\r\n", "\\n").replace('\n', "\\n").replace('\r', "\\n");
            kv(out, "テキスト", text);
            kv(out, "文字毎に個別オブジェクト", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "自動スクロール", check_val(cx, p0, s0.cb, 2).to_string());
            kv(out, "移動座標上に表示", check_val(cx, p0, s0.cb, 1).to_string());
            kv(out, "オブジェクトの長さを自動調節", (e[1] as i32).to_string());
        }
        4 => {
            let e = &d[ex..ex + 12];
            let _ = writeln!(out, "effect.name=図形");
            kv(out, "図形の種類", SHAPES.get(u32le(e, 0) as usize).unwrap_or(&"背景").to_string());
            kv(out, "サイズ", track_str(cx, &ms, 0, &td("", 1.0, 0)));
            kv(out, "縦横比", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "ライン幅", track_str(cx, &ms, 2, &td("", 1.0, 0)));
            kv(out, "色", color_hex(&e[4..7]));
            kv(out, "角を丸くする", check_val(cx, p0, s0.cb, 0).to_string());
        }
        10 | 11 => {
            // 拡張描画の並び: X Y Z 拡大率 透明度 縦横比 X軸回転 Y軸回転 Z軸回転 中心X 中心Y 中心Z
            let ext = id == 11;
            let _ = writeln!(out, "effect.name=標準描画");
            kv(out, "X", track_str(cx, &ms, 0, &td("", 10.0, 2)));
            kv(out, "Y", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "Z", track_str(cx, &ms, 2, &td("", 10.0, 2)));
            let _ = writeln!(out, "Group=1");
            let z = || "0.00".to_string();
            kv(out, "中心X", if ext { track_str(cx, &ms, 9, &td("", 10.0, 2)) } else { z() });
            kv(out, "中心Y", if ext { track_str(cx, &ms, 10, &td("", 10.0, 2)) } else { z() });
            kv(out, "中心Z", if ext { track_str(cx, &ms, 11, &td("", 10.0, 2)) } else { z() });
            let _ = writeln!(out, "Group3=1");
            kv(out, "X軸回転", if ext { track_str(cx, &ms, 6, &td("", 100.0, 2)) } else { z() });
            kv(out, "Y軸回転", if ext { track_str(cx, &ms, 7, &td("", 100.0, 2)) } else { z() });
            kv(out, "Z軸回転", if ext { track_str(cx, &ms, 8, &td("", 100.0, 2)) } else { track_str(cx, &ms, 5, &td("", 100.0, 2)) });
            let _ = writeln!(out, "Group2=1");
            kv(out, "拡大率", track_str(cx, &ms, 3, &td("", 100.0, 3)));
            kv(out, "縦横比", if ext { track_str(cx, &ms, 5, &td("", 100.0, 3)) } else { "0.000".into() });
            kv(out, "透明度", track_str(cx, &ms, if ext { 4 } else { 4 }, &td("", 10.0, 2)));
            let bm = u32le(d, ex) as usize;
            kv(out, "合成モード", BLEND.get(bm).unwrap_or(&"通常").to_string());
            if ext { bump(&mut cx.report.warns, "拡張描画の縦横比のスケールは未検証".into()); }
        }
        1 => {
            let _ = writeln!(out, "effect.name=画像ファイル");
            let path = sjis(&d[(ex + 4).min(d.len())..(ex + 264).min(d.len())]);
            if !path.is_empty() { bump(&mut cx.report.media, path.clone()); }
            kv(out, "ファイル", path);
            kv(out, "表示番号", "0,0,再生範囲,0".into());
            kv(out, "再生速度", "100.00".into());
            kv(out, "ループ再生", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "連番ファイル", "0".into());
        }
        5 => {
            let _ = writeln!(out, "effect.name=フレームバッファ");
            kv(out, "アルファチャンネルを維持", "1".into());
            kv(out, "フレームバッファをクリア", check_val(cx, p0, s0.cb, 0).to_string());
        }
        15 => {
            let _ = writeln!(out, "effect.name=色調補正");
            kv(out, "明るさ", track_str(cx, &ms, 0, &td("", 10.0, 2)));
            kv(out, "コントラスト", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "ガンマ", "0.00".into());
            kv(out, "色相", track_str(cx, &ms, 2, &td("", 10.0, 2)));
            kv(out, "輝度", track_str(cx, &ms, 3, &td("", 10.0, 2)));
            kv(out, "彩度", track_str(cx, &ms, 4, &td("", 10.0, 2)));
            kv(out, "飽和する", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "色空間", "YUV".into());
        }
        23 => {
            let _ = writeln!(out, "effect.name=発光");
            kv(out, "強さ", track_str(cx, &ms, 0, &td("", 10.0, 1)));
            kv(out, "拡散", track_str(cx, &ms, 1, &td("", 1.0, 0)));
            kv(out, "しきい値", track_str(cx, &ms, 2, &td("", 10.0, 1)));
            kv(out, "拡散速度", track_str(cx, &ms, 3, &td("", 1.0, 0)));
            kv(out, "光色", if s0.en >= 3 { color_hex(&d[ex..ex + 3]) } else { "ffffff".into() });
            kv(out, "サイズ固定", check_val(cx, p0, s0.cb, 0).to_string());
        }
        35 => {
            let _ = writeln!(out, "effect.name=縁取り");
            kv(out, "サイズ", track_str(cx, &ms, 0, &td("", 1.0, 0)));
            kv(out, "ぼかし", track_str(cx, &ms, 1, &td("", 1.0, 0)));
            kv(out, "縁色", color_hex(&d[ex..ex + 3]));
            kv(out, "パターン画像", sjis(&d[ex + 4..(ex + 260).min(d.len())]));
        }
        36 => {
            let _ = writeln!(out, "effect.name=凸エッジ");
            kv(out, "幅", track_str(cx, &ms, 0, &td("", 1.0, 0)));
            kv(out, "高さ", track_str(cx, &ms, 1, &td("", 100.0, 2)));
            kv(out, "角度", track_str(cx, &ms, 2, &td("", 10.0, 2)));
        }
        37 => {
            let _ = writeln!(out, "effect.name=エッジ抽出");
            kv(out, "強さ", track_str(cx, &ms, 0, &td("", 10.0, 1)));
            kv(out, "しきい値", track_str(cx, &ms, 1, &td("", 100.0, 2)));
            kv(out, "色", color_hex(&d[ex..ex + 3]));
            kv(out, "輝度エッジを抽出", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "透明度エッジを抽出", check_val(cx, p0, s0.cb, 1).to_string());
        }
        39 => {
            let _ = writeln!(out, "effect.name=フェード");
            kv(out, "イン", track_str(cx, &ms, 0, &td("", 100.0, 2)));
            kv(out, "アウト", track_str(cx, &ms, 1, &td("", 100.0, 2)));
        }
        40 => {
            let _ = writeln!(out, "effect.name=ワイプ");
            kv(out, "イン", track_str(cx, &ms, 0, &td("", 100.0, 2)));
            kv(out, "アウト", track_str(cx, &ms, 1, &td("", 100.0, 2)));
            kv(out, "ぼかし", track_str(cx, &ms, 2, &td("", 1.0, 0)));
            let t = u16le(d, ex) as usize;
            kv(out, "ワイプの種類", match t { 2 => "ワイプ(時計)".to_string(), _ => {
                bump(&mut cx.report.warns, format!("ワイプの種類 #{} の名前対応が未確認(番号のまま出力)", t)); format!("#{}", t) } });
            kv(out, "縦横比固定", "1".into());
            kv(out, "反転(イン)", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "反転(アウト)", check_val(cx, p0, s0.cb, 1).to_string());
        }
        41 => {
            let _ = writeln!(out, "effect.name=マスク");
            kv(out, "X", track_str(cx, &ms, 0, &td("", 10.0, 1)));
            kv(out, "Y", track_str(cx, &ms, 1, &td("", 10.0, 1)));
            let _ = writeln!(out, "Group=1");
            kv(out, "回転", track_str(cx, &ms, 2, &td("", 100.0, 2)));
            kv(out, "サイズ", track_str(cx, &ms, 3, &td("", 1.0, 0)));
            kv(out, "縦横比", track_str(cx, &ms, 4, &td("", 10.0, 2)));
            kv(out, "ぼかし", track_str(cx, &ms, 5, &td("", 1.0, 0)));
            let t = u16le(d, ex) as usize;
            kv(out, "マスクの種類", match t { 2 => "円".to_string(), _ => {
                bump(&mut cx.report.warns, format!("マスクの種類 #{} の名前対応が未確認(番号のまま出力)", t)); format!("#{}", t) } });
            kv(out, "シーンの長さを合わせる", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "マスクの反転", check_val(cx, p0, s0.cb, 1).to_string());
            kv(out, "元のサイズに合わせる", check_val(cx, p0, s0.cb, 2).to_string());
        }
        42 => {
            let _ = writeln!(out, "effect.name=斜めクリッピング");
            kv(out, "中心X", track_str(cx, &ms, 0, &td("", 1.0, 1)));
            kv(out, "中心Y", track_str(cx, &ms, 1, &td("", 1.0, 1)));
            let _ = writeln!(out, "Group=1");
            kv(out, "角度", track_str(cx, &ms, 2, &td("", 10.0, 2)));
            kv(out, "ぼかし", track_str(cx, &ms, 3, &td("", 1.0, 0)));
            kv(out, "幅", track_str(cx, &ms, 4, &td("", 1.0, 0)));
        }
        51 => {
            let _ = writeln!(out, "effect.name=座標");
            kv(out, "X", track_str(cx, &ms, 0, &td("", 10.0, 2)));
            kv(out, "Y", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "Z", track_str(cx, &ms, 2, &td("", 10.0, 2)));
            let _ = writeln!(out, "Group=1");
        }
        52 => {
            let _ = writeln!(out, "effect.name=拡大率");
            kv(out, "拡大率", track_str(cx, &ms, 0, &td("", 100.0, 3)));
            kv(out, "X", track_str(cx, &ms, 1, &td("", 100.0, 3)));
            kv(out, "Y", track_str(cx, &ms, 2, &td("", 100.0, 3)));
            kv(out, "Z", "100.000".into());
        }
        55 => {
            let _ = writeln!(out, "effect.name=領域拡張");
            for (i, n) in ["上", "下", "左", "右"].iter().enumerate() {
                kv(out, n, track_str(cx, &ms, i, &td("", 1.0, 0)));
            }
            kv(out, "塗りつぶし", check_val(cx, p0, s0.cb, 0).to_string());
        }
        60 => {
            let _ = writeln!(out, "effect.name=反転");
            for (i, n) in ["上下反転", "左右反転", "輝度反転", "色相反転", "透明度反転"].iter().enumerate() {
                kv(out, n, check_val(cx, p0, s0.cb, i).to_string());
            }
        }
        63 => {
            let _ = writeln!(out, "effect.name=ラスター");
            kv(out, "横幅", track_str(cx, &ms, 0, &td("", 1.0, 0)));
            kv(out, "高さ", track_str(cx, &ms, 1, &td("", 1.0, 0)));
            kv(out, "偏り", "0.0".into());
            kv(out, "周期", track_str(cx, &ms, 2, &td("", 100.0, 2)));
            kv(out, "縦ラスター", check_val(cx, p0, s0.cb, 0).to_string());
            kv(out, "ランダム振幅", check_val(cx, p0, s0.cb, 1).to_string());
        }
        70 => {
            let _ = writeln!(out, "effect.name=ノイズ");
            kv(out, "強さ", track_str(cx, &ms, 0, &td("", 10.0, 1)));
            kv(out, "速度X", track_str(cx, &ms, 1, &td("", 10.0, 1)));
            kv(out, "速度Y", track_str(cx, &ms, 2, &td("", 10.0, 1)));
            kv(out, "変化速度", track_str(cx, &ms, 3, &td("", 10.0, 1)));
            kv(out, "周期X", track_str(cx, &ms, 4, &td("", 100.0, 2)));
            kv(out, "周期Y", track_str(cx, &ms, 5, &td("", 100.0, 2)));
            kv(out, "渦度", "0.0".into());
            kv(out, "しきい値", track_str(cx, &ms, 6, &td("", 10.0, 1)));
            kv(out, "シード", "0".into());
            kv(out, "合成モード", "アルファ値と乗算".into());
            kv(out, "ノイズの種類", "Type1".into());
            bump(&mut cx.report.warns, "ノイズの合成モード/種類は既定値で出力(対応未確認)".into());
        }
        71 => {
            let _ = writeln!(out, "effect.name=色ずれ");
            kv(out, "ずれ幅", track_str(cx, &ms, 0, &td("", 1.0, 1)));
            kv(out, "角度", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "強さ", track_str(cx, &ms, 2, &td("", 1.0, 0)));
            let t = u32le(d, ex) as usize;
            let names = ["赤緑A", "赤緑B", "赤青A", "赤青B", "緑青A", "緑青B"];
            kv(out, "色ずれの種類", match names.get(t) { Some(n) => n.to_string(), None => format!("#{}", t) });
            if t != 0 { bump(&mut cx.report.warns, "色ずれの種類は先頭(赤緑A)以外の名前対応が未確認".into()); }
        }
        73 => {
            let _ = writeln!(out, "effect.name=単色化");
            kv(out, "強さ", track_str(cx, &ms, 0, &td("", 10.0, 1)));
            kv(out, "色", color_hex(&d[ex..ex + 3]));
            kv(out, "輝度を保持する", check_val(cx, p0, s0.cb, 0).to_string());
        }
        75 => {
            let _ = writeln!(out, "effect.name=グラデーション");
            kv(out, "強さ", track_str(cx, &ms, 0, &td("", 10.0, 1)));
            kv(out, "中心X", track_str(cx, &ms, 1, &td("", 1.0, 1)));
            kv(out, "中心Y", track_str(cx, &ms, 2, &td("", 1.0, 1)));
            let _ = writeln!(out, "Group=1");
            kv(out, "角度", track_str(cx, &ms, 3, &td("", 10.0, 2)));
            kv(out, "幅", track_str(cx, &ms, 4, &td("", 1.0, 0)));
            kv(out, "合成モード", "通常".into());
            kv(out, "形状", "線形".into());
            kv(out, "色補間", "RGB".into());
            kv(out, "開始色", color_hex(&d[ex + 4..ex + 7]));
            kv(out, "終了色", color_hex(&d[ex + 8..ex + 11]));
            kv(out, "パターン画像", String::new());
            bump(&mut cx.report.warns, "グラデーションの合成モード/形状/色補間は既定値で出力(対応未確認)".into());
        }
        94 => {
            let _ = writeln!(out, "effect.name=グループ制御");
            kv(out, "X", track_str(cx, &ms, 0, &td("", 10.0, 2)));
            kv(out, "Y", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "Z", track_str(cx, &ms, 2, &td("", 10.0, 2)));
            let _ = writeln!(out, "Group=1");
            kv(out, "X軸回転", track_str(cx, &ms, 4, &td("", 100.0, 2)));
            kv(out, "Y軸回転", track_str(cx, &ms, 5, &td("", 100.0, 2)));
            kv(out, "Z軸回転", track_str(cx, &ms, 6, &td("", 100.0, 2)));
            kv(out, "拡大率", track_str(cx, &ms, 3, &td("", 100.0, 3)));
            kv(out, "対象レイヤー数", "0".into());
            if u32le(d, ex) != 0 { bump(&mut cx.report.warns, "グループ制御の対象レイヤー数は未対応(0で出力)".into()); }
        }
        95 => {
            let _ = writeln!(out, "effect.name=カメラ制御");
            kv(out, "X", track_str(cx, &ms, 0, &td("", 10.0, 2)));
            kv(out, "Y", track_str(cx, &ms, 1, &td("", 10.0, 2)));
            kv(out, "Z", track_str(cx, &ms, 2, &td("", 10.0, 2)));
            let _ = writeln!(out, "Group=1");
            kv(out, "目標X", track_str(cx, &ms, 3, &td("", 10.0, 2)));
            kv(out, "目標Y", track_str(cx, &ms, 4, &td("", 10.0, 2)));
            kv(out, "目標Z", track_str(cx, &ms, 5, &td("", 10.0, 2)));
            let _ = writeln!(out, "Group2=1");
            kv(out, "目標レイヤー", "0".into());
            kv(out, "焦点レイヤー", "0".into());
            kv(out, "傾き", track_str(cx, &ms, 7, &td("", 100.0, 2)));
            kv(out, "深度ぼけ", track_str(cx, &ms, 8, &td("", 100.0, 2)));
            kv(out, "視野角", track_str(cx, &ms, 9, &td("", 100.0, 2)));
            kv(out, "対象レイヤー数", "0".into());
        }
        79 => {
            let idx = u16le(d, ex);
            match idx {
                9 => {
                    let _ = writeln!(out, "effect.name=広がって登場");
                    if i32le(d, p0 + 0xf8 + 4 * s0.tb) < 0 { bump(&mut cx.report.warns, "時間が負(退場)のアニメーション効果は絶対値で出力".into()); }
                    kv(out, "時間", track_str(cx, &ms, 0, &td("", 100.0, 1)).trim_start_matches('-').to_string());
                    kv(out, "縦方向", check_val(cx, p0, s0.cb, 0).to_string());
                }
                6 => {
                    let _ = writeln!(out, "effect.name=拡大縮小して登場");
                    if i32le(d, p0 + 0xf8 + 4 * s0.tb) < 0 { bump(&mut cx.report.warns, "時間が負(退場)のアニメーション効果は絶対値で出力".into()); }
                    kv(out, "時間", track_str(cx, &ms, 0, &td("", 100.0, 1)).trim_start_matches('-').to_string());
                    kv(out, "拡大率", track_str(cx, &ms, 1, &td("", 100.0, 1)));
                    kv(out, "加減速", if check_val(cx, p0, s0.cb, 1) != 0 { "1" } else { "0" }.to_string());
                }
                17 => {
                    let _ = writeln!(out, "effect.name=点滅");
                    kv(out, "速さ", track_str(cx, &ms, 0, &td("", 1500.0, 2)));
                    kv(out, "点滅割合", track_str(cx, &ms, 1, &td("", 100.0, 1)));
                    kv(out, "点灯速度", track_str(cx, &ms, 2, &td("", 100.0, 1)));
                    kv(out, "消灯速度", track_str(cx, &ms, 3, &td("", 100.0, 1)));
                }
                _ => return false,
            }
        }
        17 => {
            let _ = writeln!(out, "effect.name=クリッピング");
            for (i, n) in ["上", "下", "左", "右"].iter().enumerate() {
                kv(out, n, track_str(cx, &ms, i, &td("", 1.0, 0)));
            }
            kv(out, "中心の位置を変更", check_val(cx, p0, s0.cb, 0).to_string());
        }
        _ => return false,
    }
    true
}

fn filter_name(id: i32) -> String {
    let n = match id {
        0 => "動画ファイル", 1 => "画像ファイル", 2 => "音声ファイル", 3 => "テキスト", 4 => "図形", 5 => "フレームバッファ",
        10 | 11 => "標準描画", 12 => "音声再生", 15 => "色調補正", 17 => "クリッピング", 23 => "発光", 35 => "縁取り",
        36 => "凸エッジ", 37 => "エッジ抽出", 39 => "フェード", 40 => "ワイプ", 41 => "マスク", 42 => "斜めクリッピング",
        51 => "座標", 52 => "拡大率", 55 => "領域拡張", 60 => "反転", 63 => "ラスター", 70 => "ノイズ", 71 => "色ずれ",
        73 => "単色化", 75 => "グラデーション", 79 => "アニメーション効果", 80 => "カスタムオブジェクト",
        94 => "グループ制御", 95 => "カメラ制御",
        _ => return format!("不明なフィルタ(id={})", id),
    };
    n.to_string()
}

fn builtin_anm(idx: u32) -> Option<&'static str> {
    Some(match idx {
        4 => "画面外から登場", 5 => "ランダム方向から登場", 6 => "拡大縮小して登場", 7 => "ランダム間隔で落ちながら登場",
        9 => "広がって登場", 11 => "何処からともなく登場", 16 => "砕け散る", 17 => "点滅", 18 => "点滅して登場",
        _ => return None,
    })
}

// ---------- プロジェクト設定 ----------
struct Proj { w: u32, h: u32, rate: u32, scale: u32, audio: u32 }

fn project_info(head_aup: &[u8], file: &[u8]) -> Proj {
    let mut p = Proj { w: 1920, h: 1080, rate: 30, scale: 1, audio: 44100 };
    // 編集ハンドル内のプロファイル名 "1920x1080_60fps_44100Hz.exedit" を最優先で利用
    if let Some(pos) = find(file, b"fps_", 0) {
        let s = pos.saturating_sub(20);
        let txt: String = file[s..(pos + 20).min(file.len())].iter().map(|&c| if c.is_ascii_graphic() { c as char } else { ' ' }).collect();
        let nums: Vec<u32> = txt.split(|c: char| !c.is_ascii_digit()).filter(|x| !x.is_empty()).filter_map(|x| x.parse().ok()).collect();
        if nums.len() >= 4 {
            let n = nums.len();
            p.w = nums[n - 4]; p.h = nums[n - 3]; p.rate = nums[n - 2]; p.audio = nums[n - 1];
        }
    }
    let _ = head_aup;
    p
}

// ---------- メイン変換 ----------
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 { eprintln!("使い方: aup2conv <入力.aup> [出力.aup2]"); process::exit(1); }
    let inp = &args[1];
    let outp = args.get(2).cloned().unwrap_or_else(|| {
        let p = std::path::Path::new(inp);
        p.with_extension("aup2").to_string_lossy().into_owned()
    });
    let raw = fs::read(inp).unwrap_or_else(|e| { eprintln!("読み込み失敗: {}", e); process::exit(1) });
    let aup = load_aup(&raw).unwrap_or_else(|e| { eprintln!("エラー: {}", e); process::exit(1) });
    let ed = aup.sections.iter().find(|(n, _)| n == "拡張編集").map(|(_, d)| d.as_slice())
        .unwrap_or_else(|| { eprintln!("エラー: 拡張編集のデータがありません"); process::exit(1) });
    let objs = parse_objects(ed).unwrap_or_else(|e| { eprintln!("エラー: {}", e); process::exit(1) });
    let tra = tra_scripts(ed);
    let proj = project_info(&aup.head, &raw);

    let mut rep = Report::default();
    let mut body = String::new();
    let mut n_out = 0usize;

    // チェーン(中間点)の結合: leader == 自分自身 の先頭に leader==先頭idx のメンバーが続く
    let mut members_of: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (i, o) in objs.iter().enumerate() {
        if o.leader >= 0 && (o.leader as usize) != i { members_of.entry(o.leader as usize).or_default().push(i); }
    }
    for (i, o) in objs.iter().enumerate() {
        if o.leader >= 0 && (o.leader as usize) != i { continue; } // メンバーは先頭側で処理
        let mut chain = vec![i];
        if let Some(m) = members_of.get(&i) { chain.extend(m.iter().copied()); }
        chain.sort();
        let last = &objs[*chain.last().unwrap()];
        // フレーム列
        let mut frames: Vec<String> = chain.iter().map(|&k| objs[k].begin.to_string()).collect();
        frames.push(last.end.to_string());

        let mut sec = String::new();
        let _ = writeln!(sec, "[{}]", n_out);
        let _ = writeln!(sec, "layer={}", o.layer);
        let _ = writeln!(sec, "scene=0");
        let _ = writeln!(sec, "frame={}", frames.join(","));
        if o.flag & 0x200 == 0 { let _ = writeln!(sec, "camera=0"); }

        // エフェクト: 主フィルタ → 標準描画 → 残り(元の順)
        let nslots = o.slots.len();
        let mut order: Vec<usize> = Vec::new();
        if nslots > 0 { order.push(0); }
        for k in 1..nslots { if o.slots[k].id == 10 || o.slots[k].id == 11 { order.push(k); } }
        for k in 1..nslots { if o.slots[k].id != 10 && o.slots[k].id != 11 { order.push(k); } }
        let mut m = 0usize;
        for &k in &order {
            let id = o.slots[k].id;
            let mut efs = String::new();
            let mem: Vec<(usize, &Slot)> = chain.iter().filter_map(|&c| objs[c].slots.get(k).map(|s| (objs[c].pos, s))).collect();
            let mut cx = Ctx { d: ed, tra: &tra, report: &mut rep };
            let handled79 = id == 79 && { let mut t = String::new(); let ok = emit_filter(&mut cx, &mut t, id, &mem); if ok { efs = t; } ok };
            if id == 79 && !handled79 {
                // アニメーション効果: スクリプト名を収集
                let p = o.pos + OBJ_SIZE + o.slots[k].eb;
                let nm = sjis(&ed[p + 4..(p + 260).min(ed.len())]);
                let nm = if !nm.is_empty() { nm } else {
                    let ix = u16le(ed, p);
                    builtin_anm(ix).map(|x| x.to_string()).unwrap_or_else(|| format!("標準スクリプト#{}", ix))
                };
                bump(&mut rep.anm, nm.clone());
                bump(&mut rep.unsupported, format!("アニメーション効果「{}」", nm));
                continue;
            }
            if !handled79 && id != 79 && emit_filter(&mut cx, &mut efs, id, &mem) == false {
                let nm = filter_name(id);
                if id < 0 { continue; }
                if id == 7 || id == 0 || id == 1 {
                    // メディア系はパスだけ拾う
                    let p = o.pos + OBJ_SIZE + o.slots[k].eb;
                    if p + 264 <= ed.len() {
                        let pth = sjis(&ed[p + 4..p + 264]);
                        if pth.contains('\\') || pth.contains(':') { bump(&mut rep.media, pth); }
                    }
                }
                if !o.name.is_empty() && id >= 80 { bump(&mut rep.custom, o.name.clone()); }
                bump(&mut rep.unsupported, nm);
                continue;
            }
            let _ = writeln!(sec, "[{}.{}]", n_out, m);
            sec.push_str(&efs);
            if ed[o.pos + 0xe4 + k] & 1 == 0 { let _ = writeln!(sec, "effect.disable=1"); }
            m += 1;
        }
        if m == 0 { continue; }
        body.push_str(&sec);
        n_out += 1;
    }

    // プロジェクトヘッダ
    let mut out = String::new();
    let _ = writeln!(out, "[project]\nversion=2012200\nfile={}\ndisplay.scene=0\npreview.scene=0\ndisplay.scene.list.label=", outp);
    let _ = writeln!(out, "[scene.0]\nscene=0\nname=Root\nlabel=\nvideo.width={}\nvideo.height={}\nvideo.rate={}\nvideo.scale={}\naudio.rate={}",
        proj.w, proj.h, proj.rate, proj.scale, proj.audio);
    let _ = writeln!(out, "cursor.frame=0\ncursor.layer=0\npreview.frame=0\ndisplay.frame=0\ndisplay.layer=0\ndisplay.zoom=10000\ndisplay.order=0\ndisplay.camera=\ndisplay.grid.x=16,-16\ndisplay.grid.y=16,-16\ndisplay.grid.width=200\ndisplay.grid.height=200\ndisplay.grid.step=200.000000\ndisplay.grid.range=10000.000000\ndisplay.tempo.bpm=120.000000\ndisplay.tempo.beat=4\ndisplay.tempo.start=0.000000\ndisplay.tempo.offset=0.000000\ndisplay.tempo.lock=0");
    out.push_str(&body);
    fs::write(&outp, out.replace('\n', "\r\n")).unwrap_or_else(|e| { eprintln!("書き込み失敗: {}", e); process::exit(1) });

    // ---------- レポート ----------
    println!("変換完了: {} オブジェクト → {} ({}x{} {}fps)", n_out, outp, proj.w, proj.h, proj.rate);
    let sec = |t: &str, m: &BTreeMap<String, usize>| {
        if m.is_empty() { return; }
        println!("\n■ {}", t);
        for (k, v) in m { println!("  {} ({}回)", k, v); }
    };
    sec("必要なトラックバー変化スクリプト(.tra)", &rep.scripts);
    sec("必要なアニメーション効果(スクリプト) ※未変換", &rep.anm);
    sec("未対応エフェクト(変換されず除外)", &rep.unsupported);
    sec("使用フォント", &rep.fonts);
    sec("参照メディアファイル", &rep.media);
    sec("注意", &rep.warns);
    let plugs: Vec<&str> = aup.sections.iter().map(|(n, _)| n.as_str()).filter(|n| *n != "拡張編集").collect();
    if !plugs.is_empty() {
        println!("\n■ プロジェクトに設定が保存されているフィルタプラグイン");
        for p in plugs { println!("  {}", p); }
    }
}