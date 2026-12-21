module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem compact_sheet {p : ℕ} (b : ℂ) (hp : 0 < p) :
    IsCompact (closure (sheet p b)) := by
  -- BEGIN PROOF
  let B : Set ℂ := closedBall 0 2
  have hB : IsCompact B := isCompact_closedBall _ _
  have hsub : sheet p b ⊆ B ×ˢ B := by
    intro w hw
    have ha : Attracts p w.1 w.2 := ⟨hp, hw.2.1, by
      simpa only [disk, mem_ball, dist_zero_right, Prod.mk.eta] using hw.2.2⟩
    have hc : w.1 ∈ mandelbrotSet := interior_subset (locus_interior p ⟨w.2, ha⟩)
    simpa only [B, mem_prod, mem_closedBall, dist_zero_right] using marked_bounds ha hc
  exact (hB.prod hB).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (hB.isClosed.prod hB.isClosed))
  -- END PROOF

end LeanLibrary.BoundaryExtension
