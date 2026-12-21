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

theorem zero_difference {x y : ℂ} (hb : ∀ n : ℕ, ‖x-y‖ ≤ neighborBound n) : x = y := by
  -- BEGIN PROOF
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto geometric_zero (Eventually.of_forall hb)))
  -- END PROOF

end LeanLibrary.HighContraction
