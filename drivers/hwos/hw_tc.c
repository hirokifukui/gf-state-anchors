/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Copyright (c) 2026 Hiroki Fukui. */
/* Host driver for the hwOS deco engine (src/p2_deco.c, hwos_code 794b0dc), compiled with -DUNIX after
   p2_deco_host.diff, which makes three fixed-size memcpy calls per-array for the host (see drivers/README.md).
   The engine file is included so that its static state (GF_depth_norm) can be read.
   stdin : depth_m bt_min gfl gfh descent_m_per_min
   stdout: depth bt gfl gfh anchor_m | A d0 d1 t; S d d t; ...   (depths in hwOS metres, times in minutes)
   The dive is fed as in dive mode: the engine is invoked twice per second (INVOKES_PER_SECOND = 2),
   real tissues are updated every 2 s at the pressure given, and a normal plan is restarted whenever
   the previous one has completed (as divemode.asm does). Pressure: surface 1000 mbar, 100 mbar per
   grid metre (the same absolute pressures as the other harnesses). The schedule printed is the plan
   completed after the last bottom sample: stops from char_O_deco_depth/time (whole minutes),
   ascents between them at 10 m/min (the engine's own simulation speed: 1 m per 6 s). */
#include "p2_deco_host.c"
#include <stdio.h>
#include <stdlib.h>

static void setup(int gl, int gh)
{
	int i;
	int_I_pres_surface = 1000;
	int_I_pres_respiration = 1000;
	char_I_model = 1;
	char_I_GF_Low_percentage = gl;
	char_I_GF_High_percentage = gh;
	char_I_last_stop_depth = 3;
	char_I_saturation_multiplier = 100;
	char_I_desaturation_multiplier = 100;
	char_I_current_gas_num = 1;
	char_I_current_gas_type = 1;
	char_I_O2_ratio = 21;
	char_I_He_ratio = 0;
	for (i = 0; i < NUM_GAS; i++) {
		char_I_deco_O2_ratio[i] = 0; char_I_deco_He_ratio[i] = 0;
		char_I_deco_gas_type[i] = 0; char_I_deco_gas_change[i] = 0;
	}
	char_I_deco_O2_ratio[0] = 21; char_I_deco_gas_type[0] = 1;   /* gas 1: air, type First */
	char_I_ppO2_max_work = 140; char_I_ppO2_max_deco = 160; char_I_ppO2_min = 16; char_I_ppO2_min_loop = 16;
	char_I_extra_time = 0; char_I_sim_advance_time = 0; char_I_gas_change_time = 0;
	char_I_altitude_wait = 0;
	char_O_main_status = 0;                     /* OC, no gas-volume or TR functions */
	sim_pres_respiration = 1.0; real_pres_respiration = 1.0;
	deco_clear_tissue();
	char_O_deco_status = INITIALIZE_START_NORM;
}

static int halfsec_calls = 0;
static void step_half_second(int pres_mbar)
{
	int_I_pres_respiration = pres_mbar;
	deco_calc_hauptroutine();
	halfsec_calls++;
	/* restart a normal plan when the previous one has completed */
	if (char_O_deco_status & COMPLETED_NORM) {
		char_O_deco_status &= ~COMPLETED_NORM;
		char_O_deco_status |= START_NORM;
	}
}

static double plan_tts(double depth, double *target){
	int i, top=-1; double sum=0; *target=0;
	for (i = 0; i < NUM_STOPS; i++) if (char_O_deco_depth[i] && char_O_deco_time[i]) { if (top<0) *target=char_O_deco_depth[i]; top=i; sum+=char_O_deco_time[i]; }
	return sum*60.0 + depth/10.0*60.0;
}
int main(void)
{
	double d, bt, rate; int gl, gh;
	while (scanf("%lf %lf %d %d %lf", &d, &bt, &gl, &gh, &rate) == 5) {
		int k, n;
		setup(gl, gh);
		int tdesc = (int)(d / rate * 60.0 + 0.5), ttot = (int)(bt * 60.0 + 0.5);
		for (k = 0; k < ttot; k++) {
			double depth = (k + 1 <= tdesc) ? d * (k + 1) / (double)tdesc : d;
			int p = (int)(1000.0 + 100.0 * depth + 0.5);
			step_half_second(p); step_half_second(p);
		}
		for (n = 0; n < 8 && !(char_O_deco_status & COMPLETED_NORM); n++) {
			int_I_pres_respiration = (int)(1000.0 + 100.0 * d + 0.5);
			deco_calc_hauptroutine();
		}
		double depth = d * 100.0 / (METER_TO_BAR * 1000.0), t = bt*60.0, target, pred0, up=0, dn=0;
		pred0 = t + plan_tts(depth, &target);
		long guard=0;
		while (depth > 1e-6 && guard++ < 200000) {
			double tts = plan_tts(depth, &target);
			double pred = t + tts;
			if (pred-pred0>up) up=pred-pred0; if (pred0-pred>dn) dn=pred0-pred;
			if (depth > target + 1e-6) { depth -= 10.0/60.0*2.0; if (depth < target) depth = target; }
			int p = (int)(1000.0 + 100.0 * depth * (METER_TO_BAR*1000.0/100.0) + 0.5);
			step_half_second(p); step_half_second(p); step_half_second(p); step_half_second(p);
			t += 2.0;
		}
		printf("%g %g %d %d %.3f %.3f %.3f %.3f\n", d, bt, gl, gh, pred0/60.0, t/60.0, up/60.0, dn/60.0);
		fflush(stdout);
	}
	return 0;
}
