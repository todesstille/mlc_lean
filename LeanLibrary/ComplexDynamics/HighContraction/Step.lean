module

public import LeanLibrary.ComplexDynamics.HighContraction.Defs

public section

namespace LeanLibrary.HighContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants

theorem high_difference {c z : ℂ} {f g F G : ℂ → ℂ} {n : ℕ}
    (hf : f z ^ 2 = scaledRadicand c F z) (hg : g z ^ 2 = scaledRadicand c G z)
    (ha : 3/4 ≤ (f z).re) (hb : 3/4 ≤ (g z).re)
    (he : ‖F (radiusStep c z) - G (radiusStep c z)‖ ≤ neighborBound n) :
    ‖f z - g z‖ ≤ neighborBound (n+1) := by
  -- BEGIN PROOF
  refine neighbor_decay (neighbor_sum ha hb) ?_ he
  calc
    (f z - g z) * (f z + g z) = f z ^ 2 - g z ^ 2 := by ring
    _ = F (radiusStep c z) - G (radiusStep c z) := by
      rw [hf, hg, scaledRadicand, scaledRadicand]
      ring
  -- END PROOF

end LeanLibrary.HighContraction
