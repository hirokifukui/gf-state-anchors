// dive-deco on the grids of the technical report: one line per dive, "GF-Low GF-High depth bottom_time total_stop_time time_to_surface" (m, min).
// usage: cargo run --release --example gridruns -- bt|gl|b
use dive_deco::{BuhlmannConfig, BuhlmannModel, DecoModel, DecoStageType, Depth, Gas, Time};
fn run(gl: u8, gh: u8, d: u32, bt: u32) {
    let (z, t) = (d as f64, bt as f64);
    let cfg = BuhlmannConfig::new().with_gradient_factors(gl, gh).with_surface_pressure(1000);
    let mut m = BuhlmannModel::new(cfg);
    let air = Gas::air();
    m.record_travel(Depth::from_meters(z), Time::from_minutes(z / 20.0), &air);
    m.record(Depth::from_meters(z), Time::from_minutes(t - z / 20.0), &air);
    let r = m.deco(vec![air]).unwrap();
    let stops: f64 = r.deco_stages.iter().filter(|s| s.stage_type == DecoStageType::DecoStop).map(|s| s.duration.as_minutes()).sum();
    println!("{} {} {} {} {:.6} {:.6}", gl, gh, d, bt, stops, r.tts.as_minutes());
}
fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("bt") => for (a, b) in [(30u8, 70u8), (30, 80), (40, 80), (20, 70), (30, 85), (50, 80), (40, 85)] {
            for d in (18..=60).step_by(3) { for t in 10..=90 { run(a, b, d, t); } } },
        Some("gl") => for b in [70u8, 80, 90] { for d in (18..=60).step_by(3) { for t in (10..=90).step_by(10) {
            for a in (10u8..=50).step_by(5) { run(a, b, d, t); } } } },
        Some("b") => for (a, b) in [(30u8, 70u8), (55, 70), (55, 55), (70, 70)] {
            for d in (15..=54).step_by(3) { for t in 5..=120 { run(a, b, d, t); } } },
        _ => panic!("grid: bt, gl or b"),
    }
}
