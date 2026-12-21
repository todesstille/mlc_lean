module

public import LeanLibrary.ComplexDynamics.ParameterRoots.Defs

public section

namespace LeanLibrary.ParameterRoots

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
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct

theorem undo_analytic {f g : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z) (hf : AnalyticAt ℂ f (g z))
    (hd : deriv f (g z) ≠ 0) (ha : AnalyticAt ℂ (f ∘ g) z) :
    AnalyticAt ℂ g z := by
  -- BEGIN PROOF
  have hi := (hf.analyticAt_localInverse hd).comp_of_eq ha rfl
  exact hi.congr (hg (hf.hasStrictDerivAt.eventually_left_inverse hd))
  -- END PROOF

end LeanLibrary.ParameterRoots
