module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem outside_criterion {c z : ℂ} :
    z ∈ outside c ↔ Tendsto (fun n : ℕ => ‖(quadraticMap c)^[n] z‖) atTop atTop := by
  -- BEGIN PROOF
  simpa only [outside, eval_quadraticPoly_eq_quadraticMap] using
    (Polynomial.mem_escapingSet_iff_tendsto_norm_atTop
      (P := quadraticPoly c) (z := z) (by simp))
  -- END PROOF

end LeanLibrary.ExternalApproximants
