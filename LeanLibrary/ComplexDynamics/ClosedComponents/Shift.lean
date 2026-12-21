module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem cyclic_period {p : ℕ} {c w : ℂ} (hp : 0 < p) (hf : (quadraticMap c)^[p] w = w) (j : ℕ) :
    minimalPeriod (quadraticMap c) ((quadraticMap c)^[j] w) = minimalPeriod (quadraticMap c) w := by
  -- BEGIN PROOF
  have hperiod : IsPeriodicPt (quadraticMap c) p w := hf
  exact minimalPeriod_apply_iterate (mk_mem_periodicPts hp hperiod) j
  -- END PROOF

end LeanLibrary.ClosedComponents
