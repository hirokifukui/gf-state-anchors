"""Two side figures in the text: §3.1 altitude hold-safety condition and §3.2 slow compartments still loading at stops."""
import numpy as np, model as M
# §3.1: P0 = 0.7 bar, tissue in equilibrium with air at 2.9 m; smallest GF g for which compartment 16 is within the
# tolerated pressure of the surface: P <= P0 + g*(A + P0/B - P0).
P0=0.7; P=M.F*(P0+2.9/10-M.W); i=15
g=(P-P0)/(M.A[i]+P0/M.B[i]-P0)
print(f"altitude: P0 {P0} bar, equilibrium at 2.9 m: compartment 16 needs g >= {g:.3f}")
# §3.2: after 25 min at 30 m from surface equilibrium (travel neglected), compartments below the inspired pressure at 6 m.
Pt=M.hold(M.q(0)*np.ones(16),30,25.0)
below=[j+1 for j in range(16) if Pt[j]<M.q(6)]
print(f"after 25 min at 30 m: compartments below the inspired N2 pressure at 6 m ({M.q(6):.4f} bar): {below}")
