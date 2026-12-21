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

theorem step_domain (c : ℂ) {z : ℂ} (hz : z ∈ puncturedBall) (n : ℕ) : highIter c n z ∈ puncturedBall := by
  -- BEGIN PROOF
  have hm : MapsTo (radiusStep c) puncturedBall puncturedBall := fun _ h => scaled_punctured c h
  exact hm.iterate n hz
  -- END PROOF

end LeanLibrary.ScaledIteration
