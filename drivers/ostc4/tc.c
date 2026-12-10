/* Time-consistency harness for OSTC4 buehlmann_calc_deco: plan at end of bottom, then follow the
   current plan in 10-s steps (ascend at asc m/min towards the deepest remaining stop, else hold),
   recomputing every step as the device does. stdin: depth bt gfl gfh rate. stdout: depth bt gfl gfh
   pred0_min actual_surf_min max_up_min max_down_min (pred = t + TTS) */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "buehlmann.h"
#include "decom.h"
extern float gGF_low_depth_bar;
static double stop_depth(int i){ return (i==0)?3.0:6.0+3.0*(i-1); }
int main(void){
  double d, bt, rate; int gl, gh; float asc=10.0f, surf=1.0f;
  while (scanf("%lf %lf %d %d %lf",&d,&bt,&gl,&gh,&rate)==5){
    static SLifeData L; static SDiveSettings S; static SDecoinfo I;
    gGF_low_depth_bar=0.0f; memset(&L,0,sizeof L); memset(&S,0,sizeof S); memset(&I,0,sizeof I);
    decom_reset_with_ambientmbar(surf,&L); L.pressure_surface_bar=surf;
    SGas air; memset(&air,0,sizeof air); air.nitrogen_percentage=79;
    S.decogaslist[0]=air; S.gf_low=gl; S.gf_high=gh; S.ascentRate_meterperminute=asc;
    S.last_stop_depth_bar=0.3f; S.input_second_to_last_stop_depth_bar=0.6f; S.input_next_stop_increment_depth_bar=0.3f;
    float P=surf+(float)d/10.0f; int tdesc=(int)(d/rate*60.0+0.5);
    decom_tissues_exposure_stage_schreiner(tdesc,&air,surf,P,L.tissue_nitrogen_bar,L.tissue_helium_bar);
    int tb=(int)(bt*60.0-tdesc+0.5);
    /* the device recomputes during the bottom every 10 s; carry the anchor state as it does */
    for(int t=0;t<tb;t+=10){ int dt=(tb-t<10)?tb-t:10;
      decom_tissues_exposure2(dt,&air,P,L.tissue_nitrogen_bar,L.tissue_helium_bar);
      L.pressure_ambient_bar=P; L.max_depth_meter=d; L.dive_time_seconds_without_surface_time=tdesc+t+dt; buehlmann_calc_deco(&L,&S,&I); }
    double depth=d, t=bt*60.0, pred0=-1, up=0, down=0;
    int guard=0;
    while(depth>1e-6 && guard++<100000){
      L.pressure_ambient_bar=surf+(float)depth/10.0f; L.dive_time_seconds_without_surface_time=(int)t;
      buehlmann_calc_deco(&L,&S,&I);
      double pred=t+I.output_time_to_surface_seconds;
      if(pred0<0) pred0=pred; else { if(pred-pred0>up) up=pred-pred0; if(pred0-pred>down) down=pred0-pred; }
      int top=-1; for(int i=DECOINFO_STRUCT_MAX_STOPS-1;i>=0;i--) if(I.output_stop_length_seconds[i]){top=i;break;}
      double target = (top>=0)? stop_depth(top) : 0.0;
      if(depth>target+1e-6){ double nd=depth-asc*10.0/60.0; if(nd<target) nd=target;
        double secs=(depth-nd)/asc*60.0;
        decom_tissues_exposure_stage_schreiner((int)(secs+0.5),&air,surf+(float)depth/10.0f,surf+(float)nd/10.0f,L.tissue_nitrogen_bar,L.tissue_helium_bar);
        depth=nd; t+=secs; }
      else { decom_tissues_exposure2(10,&air,surf+(float)depth/10.0f,L.tissue_nitrogen_bar,L.tissue_helium_bar); t+=10; }
    }
    printf("%g %g %d %d %.3f %.3f %.3f %.3f\n",d,bt,gl,gh,pred0/60.0,t/60.0,up/60.0,down/60.0);
  }
  return 0;
}
