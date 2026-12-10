// Grid A for dive-deco: bottom time +1 (seven GF pairs) and GF_low -5 (GF_high 70/80/90), counted as pairs.
use dive_deco::{BuhlmannConfig, BuhlmannModel, DecoModel, Depth, Gas, Time};
fn tts(gl: u8, gh: u8, d: f64, bt: f64) -> f64 {
    let cfg = BuhlmannConfig::new().with_gradient_factors(gl, gh).with_surface_pressure(1000);
    let mut m = BuhlmannModel::new(cfg);
    let air = Gas::air();
    m.record_travel(Depth::from_meters(d), Time::from_minutes(d/20.0), &air);
    m.record(Depth::from_meters(d), Time::from_minutes(bt - d/20.0), &air);
    m.deco(vec![air]).unwrap().tts.as_minutes()
}
fn main() {
    let gfs: [(u8,u8);7] = [(30,70),(30,80),(40,80),(20,70),(30,85),(50,80),(40,85)];
    let (mut n, mut r, mut w) = (0, 0, 0.0f64);
    let (mut nd, mut rd) = (0, 0);
    for (gl,gh) in gfs { for d in (18..=60).step_by(3) {
        let mut prev: Option<f64> = None;
        for bt in 10..=90 { let t = tts(gl,gh,d as f64,bt as f64);
            if let Some(p) = prev { n += 1; if t < p - 1e-9 { r += 1; if p-t>w {w=p-t;} } }
            prev = Some(t);
            if d >= 21 { nd += 1; let s = tts(gl,gh,(d-3) as f64,bt as f64); if t < s - 1e-9 { rd += 1; } }
        }
    }}
    println!("bottom time +1: pairs {} reversals {} max {:.2}", n, r, w);
    println!("depth +3: pairs {} reversals {}", nd, rd);
    let (mut ng, mut rg, mut wg) = (0, 0, 0.0f64);
    for gh in [70u8,80,90] { for d in (18..=60).step_by(3) { for bt in (10..=90).step_by(10) {
        let mut prev: Option<f64> = None;
        for gl in [50u8,45,40,35,30,25,20,15,10] { let t = tts(gl,gh,d as f64,bt as f64);
            if let Some(p) = prev { ng += 1; if t < p - 1e-9 { rg += 1; if p-t>wg {wg=p-t;} } }
            prev = Some(t);
        }
    }}}
    println!("GF_low -5: pairs {} reversals {} max {:.2}", ng, rg, wg);
}
