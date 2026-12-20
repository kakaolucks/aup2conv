// aup (AviUtl) -> aup2 (AviUtl2) 変換ツール  (単一ファイル / 外部クレート不要)
//
// 使い方:  aup2conv <入力.aup> [出力.aup2]
//   出力を省略すると入力と同じ場所に .aup2 を作成します。
//   変換後、必要なスクリプト/プラグイン/メディア等と未対応項目を一覧表示します。
//
// 対応: テキスト / 図形 / 標準描画・拡張描画 / クリッピング / 音声ファイル / 音声再生
//       中間点(チェーン)結合、移動モード(直線・補間・スクリプト系イージング)
// 未対応エフェクトは出力せず、レポートに「未対応」として表示します。

use std::collections::{BTreeMap, HashMap};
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
    maps: &'a Maps,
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


// ---------- 対応表 (mapping) ----------
const DEFAULT_MAPPING: &str = r#"# aup2conv 対応表 (初代 aup のトラック/チェック/拡張データ → AviUtl2 の項目)
#
# [フィルタID] AviUtl2のエフェクト名
# 項目名 = 取得元
# 取得元の書き方:
#   T<番号>[/<割る数>][.<小数桁>]  トラックバー  例: T1/10.2  (番号は0始まり)
#   C<番号>                        チェックボックス
#   RGB<オフセット>[|既定色]       拡張データ内の色 (RGB 3バイト)
#   STR<オフセット>                拡張データ内の文字列 (CP932)
#   PATH<オフセット>               同上。素材ファイルとしてレポートにも載せる
#   ENUM<オフセット>,<幅>:名前0|名前1|...   拡張データ内の番号を名前に変換
#   CONST:<値>                     固定値
# warn = <文字列>   変換時の注意レポートに出す文言 (任意)
# [別ID] -> 元ID   別IDを元IDと同じ並びとして扱う (フィルタ版/効果版)
#
# 項目名や目盛りが AviUtl2 と違うときは、このファイルを書き換えるか、
# --mapping <ファイル> で差し替えられます(同じIDの節は丸ごと置き換え)。

[16] -> 15
[20] -> 18
[22] -> 21
[24] -> 23
[27] -> 26
[29] -> 28
[44] -> 43
[46] -> 45
[48] -> 47
[64] -> 63
[72] -> 71
[74] -> 73
[77] -> 76

[1] 画像ファイル
ファイル = PATH4
表示番号 = CONST:0,0,再生範囲,0
再生速度 = CONST:100.00
ループ再生 = C0
連番ファイル = CONST:0

[5] フレームバッファ
アルファチャンネルを維持 = CONST:1
フレームバッファをクリア = C0

[15] 色調補正
明るさ = T0/10.2
コントラスト = T1/10.2
ガンマ = CONST:0.00
色相 = T2/10.2
輝度 = T3/10.2
彩度 = T4/10.2
飽和する = C0
色空間 = CONST:YUV

[18] ぼかし
範囲 = T0
縦横比 = T1/10.2
光の強さ = T2
サイズ固定 = C0
warn = ぼかしの項目名は初代の表示名から推定(サンプルで未検証)

[19] 境界ぼかし
範囲 = T0
縦横比 = T1/10.2
透明度の境界をぼかす = C0
warn = 境界ぼかしの項目名は初代の表示名から推定(サンプルで未検証)

[21] モザイク
サイズ = T0
タイル風 = C0
warn = モザイクの項目名は初代の表示名から推定(サンプルで未検証)

[23] 発光
強さ = T0/10.1
拡散 = T1
しきい値 = T2/10.1
拡散速度 = T3
光色 = RGB0|ffffff
サイズ固定 = C0

[26] 拡散光
強さ = T0/10.1
拡散 = T1
サイズ固定 = C0
warn = 拡散光の項目名は初代の表示名から推定(サンプルで未検証)

[34] シャドー
X = T0
Y = T1
濃さ = T2/10.1
拡散 = T3
影色 = RGB0
影を別オブジェクトとして切り出す = C0
パターン画像 = STR4
warn = シャドーの項目名/チェックの対応は推定(サンプルで未検証)

[35] 縁取り
サイズ = T0
ぼかし = T1
縁色 = RGB0
パターン画像 = STR4

[35?] 枠線
# 「[ID?]」は特別版。主フィルタが四角形の図形で、ぼかしが常に0のときだけ使う。
# AviUtl2 の縁取りは角が丸くなるので、その場合だけ角を保つ「枠線」にする。
# 枠線には「ぼかし」が無い。
X = CONST:0
Y = CONST:0
サイズ = T0
丸み = CONST:0
枠色 = RGB0
パターン画像 = STR4
warn = 四角形の縁取り(ぼかし無し)は「枠線」に変換

[36] 凸エッジ
幅 = T0
高さ = T1/100.2
角度 = T2/10.2

[37] エッジ抽出
強さ = T0/10.1
しきい値 = T1/100.2
色 = RGB0
輝度エッジを抽出 = C0
透明度エッジを抽出 = C1

[38] シャープ
強さ = T0
範囲 = T1
warn = シャープの項目名は初代の表示名から推定(サンプルで未検証)

[39] フェード
イン = T0/100.2
アウト = T1/100.2

[40] ワイプ
イン = T0/100.2
アウト = T1/100.2
ぼかし = T2
ワイプの種類 = ENUM0,2:?|?|ワイプ(時計)
縦横比固定 = CONST:1
反転(イン) = C0
反転(アウト) = C1

[41] マスク
X = T0/10.1
Y = T1/10.1
Group = CONST:1
回転 = T2/100.2
サイズ = T3
縦横比 = T4/10.2
ぼかし = T5
マスクの種類 = ENUM0,2:?|?|円
シーンの長さを合わせる = C0
マスクの反転 = C1
元のサイズに合わせる = C2

[42] 斜めクリッピング
中心X = T0/1.1
中心Y = T1/1.1
Group = CONST:1
角度 = T2/10.2
ぼかし = T3
幅 = T4

[43] 放射ブラー
範囲 = T0
X = T1
Y = T2
サイズ固定 = C0
warn = 放射ブラーの項目名は初代の表示名から推定(サンプルで未検証)

[45] 方向ブラー
範囲 = T0
角度 = T1/10.2
サイズ固定 = C0
warn = 方向ブラーの項目名は初代の表示名から推定(サンプルで未検証)

[47] レンズブラー
範囲 = T0
光の強さ = T1
サイズ固定 = C0
warn = レンズブラーの項目名は初代の表示名から推定(サンプルで未検証)

[51] 座標
X = T0/10.2
Y = T1/10.2
Z = T2/10.2
Group = CONST:1

[52] 拡大率
拡大率 = T0/100.3
X = T1/100.3
Y = T2/100.3
Z = CONST:100.000

[55] 領域拡張
上 = T0
下 = T1
左 = T2
右 = T3
塗りつぶし = C0

[60] 反転
上下反転 = C0
左右反転 = C1
輝度反転 = C2
色相反転 = C3
透明度反転 = C4

[63] ラスター
横幅 = T0
高さ = T1
偏り = CONST:0.0
周期 = T2/100.2
縦ラスター = C0
ランダム振幅 = C1

[70] ノイズ
強さ = T0/10.1
速度X = T1/10.1
速度Y = T2/10.1
変化速度 = T3/10.1
周期X = T4/100.2
周期Y = T5/100.2
渦度 = CONST:0.0
しきい値 = T6/10.1
シード = CONST:0
合成モード = CONST:アルファ値と乗算
ノイズの種類 = CONST:Type1
warn = ノイズの合成モード/種類は既定値で出力(対応未確認)

[71] 色ずれ
ずれ幅 = T0/1.1
角度 = T1/10.2
強さ = T2
色ずれの種類 = ENUM0,4:赤緑A|赤緑B|赤青A|赤青B|緑青A|緑青B

[73] 単色化
強さ = T0/10.1
色 = RGB0
輝度を保持する = C0

[75] グラデーション
強さ = T0/10.1
中心X = T1/1.1
中心Y = T2/1.1
Group = CONST:1
角度 = T3/10.2
幅 = T4
合成モード = CONST:通常
形状 = CONST:線形
色補間 = CONST:RGB
開始色 = RGB4
終了色 = RGB8
パターン画像 = CONST:
warn = グラデーションの合成モード/形状/色補間は既定値で出力(対応未確認)

[94] グループ制御
X = T0/10.2
Y = T1/10.2
Z = T2/10.2
Group = CONST:1
X軸回転 = T4/100.2
Y軸回転 = T5/100.2
Z軸回転 = T6/100.2
拡大率 = T3/100.3
対象レイヤー数 = CONST:0
warn = グループ制御の対象レイヤー数は未対応(0で出力)

[95] カメラ制御
X = T0/10.2
Y = T1/10.2
Z = T2/10.2
Group = CONST:1
目標X = T3/10.2
目標Y = T4/10.2
目標Z = T5/10.2
Group2 = CONST:1
目標レイヤー = CONST:0
焦点レイヤー = CONST:0
傾き = T7/100.2
深度ぼけ = T8/100.2
視野角 = T9/100.2
対象レイヤー数 = CONST:0
"#;

#[derive(Clone)]
enum Src { T(usize, f64, usize), C(usize), Rgb(usize, String), Str(usize), Path(usize), Enum(usize, usize, Vec<String>), Const(String) }
#[derive(Clone)]
struct MapEntry { name: String, fields: Vec<(String, Src)>, warn: Option<String> }
#[derive(Default)]
struct Maps { alias: HashMap<i32, i32>, ent: HashMap<i32, MapEntry>, alt: HashMap<i32, MapEntry> }

fn parse_src(v: &str) -> Result<Src, String> {
    let num = |t: &str| t.parse::<usize>().map_err(|_| format!("数値が読めません: {}", t));
    if let Some(r) = v.strip_prefix("CONST:") { return Ok(Src::Const(r.to_string())); }
    if let Some(r) = v.strip_prefix("ENUM") {
        let (head, names) = r.split_once(':').ok_or("ENUM に : がありません")?;
        let (off, w) = head.split_once(',').ok_or("ENUM は ENUM<オフセット>,<幅>:... の形です")?;
        return Ok(Src::Enum(num(off)?, num(w)?, names.split('|').map(|x| x.to_string()).collect()));
    }
    if let Some(r) = v.strip_prefix("RGB") {
        let (off, def) = r.split_once('|').unwrap_or((r, "ffffff"));
        return Ok(Src::Rgb(num(off)?, def.to_string()));
    }
    if let Some(r) = v.strip_prefix("STR") { return Ok(Src::Str(num(r)?)); }
    if let Some(r) = v.strip_prefix("PATH") { return Ok(Src::Path(num(r)?)); }
    if let Some(r) = v.strip_prefix('C') { return Ok(Src::C(num(r)?)); }
    if let Some(r) = v.strip_prefix('T') {
        // T<番号>[/<割る数>][.<小数桁>]
        let (idx, rest) = match r.find(|c| c == '/' || c == '.') { Some(p) => (&r[..p], &r[p..]), None => (r, "") };
        let mut div = 1.0; let mut dec = 0;
        let mut rest = rest;
        if let Some(x) = rest.strip_prefix('/') {
            let e = x.find('.').unwrap_or(x.len());
            div = x[..e].parse::<f64>().map_err(|_| format!("割る数が読めません: {}", v))?;
            rest = &x[e..];
        }
        if let Some(x) = rest.strip_prefix('.') { dec = num(x)?; }
        return Ok(Src::T(num(idx)?, div, dec));
    }
    Err(format!("取得元が読めません: {}", v))
}

fn parse_mapping(text: &str, maps: &mut Maps) -> Result<(), String> {
    let mut cur: Option<(i32, bool, MapEntry)> = None;
    let mut flush = |cur: &mut Option<(i32, bool, MapEntry)>, maps: &mut Maps| { if let Some((id, alt, e)) = cur.take() { if alt { maps.alt.insert(id, e); } else { maps.ent.insert(id, e); } } };
    for (ln, raw) in text.lines().enumerate() {
        let l = raw.trim();
        if l.is_empty() || l.starts_with('#') { continue; }
        let err = |m: String| format!("{}行目: {}", ln + 1, m);
        if l.starts_with('[') {
            flush(&mut cur, maps);
            let (idp, rest) = l[1..].split_once(']').ok_or_else(|| err("] がありません".into()))?;
            let idp = idp.trim();
            let (idp, is_alt) = match idp.strip_suffix('?') { Some(x) => (x, true), None => (idp, false) };
            let id: i32 = idp.parse().map_err(|_| err("IDが数値ではありません".into()))?;
            let rest = rest.trim();
            if let Some(src) = rest.strip_prefix("->") {
                maps.alias.insert(id, src.trim().parse().map_err(|_| err("別名の元IDが数値ではありません".into()))?);
            } else {
                if !is_alt { maps.alias.remove(&id); }
                cur = Some((id, is_alt, MapEntry { name: rest.to_string(), fields: vec![], warn: None }));
            }
            continue;
        }
        let (k, v) = l.split_once('=').ok_or_else(|| err("= がありません".into()))?;
        let (k, v) = (k.trim(), v.trim());
        let e = &mut cur.as_mut().ok_or_else(|| err("[ID] の前に項目があります".into()))?.2;
        if k == "warn" { e.warn = Some(v.to_string()); continue; }
        e.fields.push((k.to_string(), parse_src(v).map_err(err)?));
    }
    flush(&mut cur, maps);
    Ok(())
}

fn emit_mapped(cx: &mut Ctx, out: &mut String, e: &MapEntry, members: &[(usize, &Slot)]) {
    let d = cx.d;
    let (p0, s0) = (members[0].0, members[0].1);
    let ms: Vec<(usize, usize)> = members.iter().map(|(p, s)| (*p, s.tb)).collect();
    let ex = p0 + OBJ_SIZE + s0.eb;
    let _ = writeln!(out, "effect.name={}", e.name);
    for (k, src) in &e.fields {
        let v = match src {
            Src::Const(c) => c.clone(),
            Src::T(i, div, dec) => if *i < s0.tn { track_str(cx, &ms, *i, &td("", *div, *dec)) } else { fnum(0, 1.0, *dec) },
            Src::C(i) => if *i < s0.cn { check_val(cx, p0, s0.cb, *i).to_string() } else { "0".into() },
            Src::Rgb(o, def) => if s0.en >= o + 3 { color_hex(&d[ex + o..ex + o + 3]) } else { def.clone() },
            Src::Str(o) | Src::Path(o) => {
                if s0.en > *o {
                    let s = sjis(&d[ex + o..(ex + s0.en).min(d.len())]);
                    if matches!(src, Src::Path(_)) && !s.is_empty() { bump(&mut cx.report.media, s.clone()); }
                    s
                } else { String::new() }
            }
            Src::Enum(o, w, names) => {
                let n = if s0.en >= o + w { match w { 1 => d[ex + o] as usize, 2 => u16le(d, ex + o) as usize, _ => u32le(d, ex + o) as usize } } else { 0 };
                match names.get(n) {
                    Some(x) if x != "?" => x.clone(),
                    _ => { bump(&mut cx.report.warns, format!("{}「{}」の番号 {} に対応する名前が未確認(番号のまま出力)", e.name, k, n)); format!("#{}", n) }
                }
            }
        };
        let _ = writeln!(out, "{}={}", k, v);
    }
    if let Some(w) = &e.warn { bump(&mut cx.report.warns, w.clone()); }
}

// 主フィルタが図形(四角形)で、このフィルタの 2番目のトラック(ぼかし)が全区間で0か
fn is_plain_rect(d: &[u8], members: &[(usize, &Slot)]) -> bool {
    let p0 = members[0].0;
    if i32le(d, p0 + 0x54) != 4 { return false; }
    let ex0 = p0 + OBJ_SIZE + u32le(d, p0 + 0x54 + 8) as usize;
    if ex0 + 4 > d.len() || u32le(d, ex0) != 2 { return false; }
    members.iter().all(|(p, s)| s.tn > 1 && i32le(d, p + 0xf8 + 4 * (s.tb + 1)) == 0 && i32le(d, p + 0x1f8 + 4 * (s.tb + 1)) == 0)
}

fn emit_filter(cx: &mut Ctx, out: &mut String, id: i32, members: &[(usize, &Slot)]) -> bool {
    let id = cx.maps.alias.get(&id).copied().unwrap_or(id);
    // [ID?] 付きの特別版: 四角形の図形で、ぼかし(T1)が常に0のときだけ使う
    if let Some(e) = cx.maps.alt.get(&id).cloned() {
        if is_plain_rect(cx.d, members) { emit_mapped(cx, out, &e, members); return true; }
    }
    if let Some(e) = cx.maps.ent.get(&id).cloned() { emit_mapped(cx, out, &e, members); return true; }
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
        10 | 11 => "標準描画", 12 => "音声再生", 15 | 16 => "色調補正", 17 => "クリッピング",
        14 => "シーンチェンジ", 18 | 20 => "ぼかし", 19 => "境界ぼかし", 21 | 22 => "モザイク", 25 => "閃光", 26 | 27 => "拡散光",
        28 | 29 => "グロー", 30 => "クロマキー", 31 => "カラーキー", 32 => "ルミナンスキー", 33 => "ライト", 34 => "シャドー",
        38 => "シャープ", 43 | 44 => "放射ブラー", 45 | 46 => "方向ブラー", 47 | 48 => "レンズブラー", 49 | 50 => "モーションブラー",
        53 => "透明度", 54 => "回転", 56 => "リサイズ", 57 => "ローテーション", 58 | 59 => "振動", 62 => "ミラー", 65 => "波紋",
        66 | 67 => "画像ループ", 68 => "極座標変換", 69 => "ディスプレイスメントマップ", 76 | 77 => "拡張色設定", 78 => "特定色域変換",
        81 => "スクリプト制御", 82 => "動画ファイル合成", 83 => "画像ファイル合成", 87 => "オブジェクト分割", 88 => "部分フィルタ",
        89 => "音量フェード", 90 | 91 => "音声ディレイ", 92 => "モノラル化", 93 => "時間制御", 96 => "カメラ制御(拡張描画)",
        97 => "カメラ効果", 98 => "シャドー(カメラ制御)", 99 => "スクリプト(カメラ制御)", 23 | 24 => "発光", 35 => "縁取り",
        36 => "凸エッジ", 37 => "エッジ抽出", 39 => "フェード", 40 => "ワイプ", 41 => "マスク", 42 => "斜めクリッピング",
        51 => "座標", 52 => "拡大率", 55 => "領域拡張", 60 | 61 => "反転", 63 | 64 => "ラスター", 70 => "ノイズ", 71 | 72 => "色ずれ",
        73 | 74 => "単色化", 75 => "グラデーション", 79 => "アニメーション効果", 80 => "カスタムオブジェクト",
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
    let mut args: Vec<String> = Vec::new();
    let mut map_path: Option<String> = None;
    let mut it = env::args().skip(1);
    while let Some(a) = it.next() {
        match a.as_str() {
            "--dump-mapping" => { print!("{}", DEFAULT_MAPPING); return; }
            "--mapping" => { map_path = it.next(); if map_path.is_none() { eprintln!("--mapping にファイルを指定してください"); process::exit(1); } }
            _ => args.push(a),
        }
    }
    if args.is_empty() { eprintln!("使い方: aup2conv [--mapping 対応表.txt] <入力.aup> [出力.aup2]\n        aup2conv --dump-mapping > mapping.txt   (既定の対応表を書き出す)"); process::exit(1); }
    let inp = &args[0];
    let outp = args.get(1).cloned().unwrap_or_else(|| {
        let p = std::path::Path::new(inp);
        p.with_extension("aup2").to_string_lossy().into_owned()
    });
    let mut maps = Maps::default();
    parse_mapping(DEFAULT_MAPPING, &mut maps).expect("内蔵の対応表が不正です");
    // 外部の対応表: --mapping 指定 > カレントの mapping.txt > 実行ファイルと同じ場所の mapping.txt
    let cand: Vec<std::path::PathBuf> = match &map_path {
        Some(p) => vec![p.into()],
        None => {
            let mut v = vec![std::path::PathBuf::from("mapping.txt")];
            if let Ok(e) = env::current_exe() { if let Some(dir) = e.parent() { v.push(dir.join("mapping.txt")); } }
            v
        }
    };
    for c in cand {
        if let Ok(t) = fs::read_to_string(&c) {
            if let Err(e) = parse_mapping(&t, &mut maps) { eprintln!("対応表 {} の読み込み失敗: {}", c.display(), e); process::exit(1); }
            eprintln!("対応表を読み込みました: {}", c.display());
            break;
        } else if map_path.is_some() { eprintln!("対応表 {} が読めません", c.display()); process::exit(1); }
    }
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
            let mut cx = Ctx { d: ed, tra: &tra, report: &mut rep, maps: &maps };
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
