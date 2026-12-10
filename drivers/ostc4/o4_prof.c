/* OSTC4 buehlmann_calc_deco on multi-segment profiles. stdin: gl gh n d1 t1 ... ; travel 18 m/min down,
   9 m/min up; device recomputes every 10 s; a surface segment (d = 0) ends the dive and the next
   dive starts with a fresh GF anchor and max depth. stdout: gl gh anchor_bar total_stop_min */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "buehlmann.h"
#include "decom.h"
extern float gGF_low_depth_bar;
int main(void){
  int gl, gh, n; float surf=1.0f;
  while (scanf("%d %d %d",&gl,&gh,&n)==3){
    static SLifeData L; static SDiveSettings S; static SDecoinfo I;
    gGF_low_depth_bar=0.0f; memset(&L,0,sizeof L); memset(&S,0,sizeof S); memset(&I,0,sizeof I);
    decom_reset_with_ambientmbar(surf,&L); L.pressure_surface_bar=surf;
    SGas air; memset(&air,0,sizeof air); air.nitrogen_percentage=79;
    S.decogaslist[0]=air; S.gf_low=gl; S.gf_high=gh; S.ascentRate_meterperminute=10.0f;
    S.last_stop_depth_bar=0.3f; S.input_second_to_last_stop_depth_bar=0.6f; S.input_next_stop_increment_depth_bar=0.3f;
    double cur=0, maxd=0; int divet=0;
    for(int s=0;s<n;s++){ double d,tm; if(scanf("%lf %lf",&d,&tm)!=2) return 1;
      int tot=(int)(tm*60+0.5);
      if(d==0 && cur==0){ /* surface interval */
        decom_tissues_exposure2(tot,&air,surf,L.tissue_nitrogen_bar,L.tissue_helium_bar);
        gGF_low_depth_bar=0.0f; maxd=0; divet=0; continue; }
      for(int t=0;t<tot;t+=10){ int dt=(tot-t<10)?tot-t:10; double nd=cur;
        if(cur<d){ nd=cur+0.3*dt; if(nd>d) nd=d; } else if(cur>d){ nd=cur-0.15*dt; if(nd<d) nd=d; }
        decom_tissues_exposure_stage_schreiner(dt,&air,surf+(float)cur/10.0f,surf+(float)nd/10.0f,L.tissue_nitrogen_bar,L.tissue_helium_bar);
        cur=nd; if(cur>maxd) maxd=cur; divet+=dt;
        L.pressure_ambient_bar=surf+(float)cur/10.0f; L.max_depth_meter=maxd; L.dive_time_seconds_without_surface_time=divet;
        buehlmann_calc_deco(&L,&S,&I); }
    }
    double tot=0; int fsd=0; for(int i=0;i<DECOINFO_STRUCT_MAX_STOPS;i++){ tot+=I.output_stop_length_seconds[i]; if(I.output_stop_length_seconds[i]>=60) fsd=3*(i+1);} 
    printf("%d %d %.3f 00 %.3f %d\n",gl,gh,gGF_low_depth_bar,tot/60.0,fsd); fflush(stdout);
  }
  return 0;
}
