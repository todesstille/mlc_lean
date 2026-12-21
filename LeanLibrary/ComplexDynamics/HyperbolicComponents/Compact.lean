module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem compact_marked {p : ℕ} {K : Set ℂ}
    (hb : ∀ w ∈ marked p K, ‖w.1‖ ≤ 2 ∧ ‖w.2‖ ≤ 2)
    (hl : ∀ w ∈ closure (marked p K), w ∈ marked p K) :
    IsCompact (marked p K) := by
  -- BEGIN PROOF
  have hclosed : IsClosed (marked p K) := closure_subset_iff_isClosed.mp (fun _ hw => hl _ hw)
  have hball := isCompact_closedBall (0 : ℂ) 2
  apply (hball.prod hball).of_isClosed_subset hclosed
  intro w hw
  simpa only [mem_prod, mem_closedBall, dist_zero_right] using hb w hw
  -- END PROOF

end LeanLibrary.HyperbolicComponents
