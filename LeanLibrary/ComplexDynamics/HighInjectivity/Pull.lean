module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Defs

public section

namespace LeanLibrary.HighInjectivity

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
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential

theorem high_pull {c z w : ℂ} {g : ℂ → ℂ} (h : HighSeries c g) (hz : z ∈ puncturedBall) (hw : w ∈ puncturedBall)
    (ho : highPoint c g (-w) = -highPoint c g w)
    (he : highPoint c g z = highPoint c g w) (hs : radiusStep c z = radiusStep c w) : z = w := by
  -- BEGIN PROOF
  have hr : (basinRadius c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  unfold radiusStep at hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hr hs) with heq | hneg
  · exact heq
  · rw [hneg, ho] at he
    exact (high_nonzero (high_maps h hw) (CharZero.eq_neg_self_iff.mp he.symm)).elim
  -- END PROOF

end LeanLibrary.HighInjectivity
