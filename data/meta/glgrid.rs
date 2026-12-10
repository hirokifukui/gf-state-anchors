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
    let (mut n, mut lo_dec, mut d_dec) = (0, 0, 0);
    let mut worst = (0.0, String::new());
    for gh in [70u8, 80, 90] { for d in (18..=60).step_by(3) { for bt in (10..=90).step_by(10) {
        let mut prev: Option<f64> = None;
        for gl in [50u8,45,40,35,30,25,20,15,10] {
            let t = tts(gl, gh, d as f64, bt as f64); n += 1;
            if let Some(p) = prev { if t < p - 1e-9 { lo_dec += 1; if p - t > worst.0 { worst = (p - t, format!("{}m {}min GF {}/{} : {:.2}->{:.2}", d, bt, gl, gh, p, t)); } } }
            prev = Some(t);
            if d >= 21 { let s = tts(gl, gh, (d-3) as f64, bt as f64); if t < s - 1e-9 { d_dec += 1; } }
        }
    }}}
    println!("runs {} | lower GF_low -> shorter TTS: {} (worst {:?}) | deeper -> shorter: {}", n, lo_dec, worst, d_dec);
}
