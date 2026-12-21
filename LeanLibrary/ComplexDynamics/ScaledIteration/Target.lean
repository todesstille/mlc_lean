module

public import LeanLibrary.ComplexDynamics.ScaledIteration.Defs

public section

namespace LeanLibrary.ScaledIteration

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

theorem iterated_target {c z : ℂ} (hd : ∀ n : ℕ, highIter c n z ∈ puncturedBall) (n : ℕ) :
    targetHeight c (highIter c n z) = (2:ℝ)^n * targetHeight c z := by
  -- BEGIN PROOF
  induction n with
  | zero => simp [highIter]
  | succ n ih =>
    have hn : highIter c n z ≠ 0 := mem_singleton_iff.not.mp (hd n).2
    have hs : highIter c (n + 1) z = radiusStep c (highIter c n z) :=
      iterate_succ_apply' (radiusStep c) n z
    rw [hs, height_double hn (step_norm c _), ih, pow_succ]
    ring
  -- END PROOF

end LeanLibrary.ScaledIteration
