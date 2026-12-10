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

/* stdin: gl gh n  d1 t1 ... dn tn   (segments: travel to d_i at 18 m/min down, 9 m/min up, then
   hold so that the segment lasts t_i minutes in total; d_i = 0 is a surface interval)
   stdout: gl gh anchor status total_stop_minutes */
static void feed_to(double *cur, double d, double tmin){
	long k, tot=(long)(tmin*60.0+0.5); double rate_dn=18.0/60.0, rate_up=9.0/60.0;
	for (k=0;k<tot;k++){
		if (*cur < d) { *cur += rate_dn; if (*cur > d) *cur = d; }
		else if (*cur > d) { *cur -= rate_up; if (*cur < d) *cur = d; }
		int p=(int)(1000.0+100.0* *cur+0.5);
		step_half_second(p); step_half_second(p);
	}
}
int main(void)
{
	int gl, gh, n;
	while (scanf("%d %d %d", &gl, &gh, &n) == 3) {
		int i; double cur=0, d=0, t;
		setup(gl, gh);
		for (i=0;i<n;i++){ if (scanf("%lf %lf",&d,&t)!=2) return 1; feed_to(&cur,d,t); }
		for (i = 0; i < 8 && !(char_O_deco_status & COMPLETED_NORM); i++) {
			int_I_pres_respiration = (int)(1000.0 + 100.0 * cur + 0.5);
			deco_calc_hauptroutine();
		}
		int tot=0, mx=0, fsd=0;
		for (i = 0; i < NUM_STOPS; i++) if (char_O_deco_depth[i] && char_O_deco_time[i]) { tot+=char_O_deco_time[i]; if (char_O_deco_time[i]>mx) mx=char_O_deco_time[i]; if (char_O_deco_depth[i]>fsd) fsd=char_O_deco_depth[i]; }
		printf("%d %d %d %02x %d %d\n", gl, gh, (int)GF_depth_norm,
		  (unsigned)(char_O_deco_warnings & DECO_WARNING_INCOMPLETE), tot, fsd);
		fflush(stdout);
	}
	return 0;
}
