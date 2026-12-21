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

theorem back_to_start {c z w : ℂ}
    (hp : ∀ n : ℕ, radiusStep c (highIter c n z) = radiusStep c (highIter c n w) →
      highIter c n z = highIter c n w)
    {n : ℕ} (hn : highIter c n z = highIter c n w) : z = w := by
  -- BEGIN PROOF
  induction n with
  | zero => exact hn
  | succ n ih =>
      apply ih
      apply hp n
      simpa only [highIter, Function.iterate_succ_apply'] using hn
  -- END PROOF

end LeanLibrary.HighInjectivity
