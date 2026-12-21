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

theorem step_power (c z : ℂ) (n : ℕ) :
    (basinRadius c : ℂ)*highIter c n z = squareIter n ((basinRadius c : ℂ)*z) := by
  -- BEGIN PROOF
  unfold highIter
  induction n with
  | zero => simp [squareIter]
  | succ n ih =>
    rw [iterate_succ_apply', square_succ, ← ih, radiusStep]
    ring
  -- END PROOF

end LeanLibrary.ScaledIteration
