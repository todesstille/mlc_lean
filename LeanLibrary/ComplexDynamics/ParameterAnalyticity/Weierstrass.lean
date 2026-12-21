module

public import LeanLibrary.ComplexDynamics.ParameterAnalyticity.Defs

public section

namespace LeanLibrary.ParameterAnalyticity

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
open LeanLibrary.ParameterRoots

theorem root_limit_analytic {U : Set ℂ} (ho : IsOpen U) (hu : U ⊆ escapingParameters)
    (he : ∀ᶠ n in atTop, DifferentiableOn ℂ (orbitRoot n) U)
    (hl : TendstoLocallyUniformlyOn orbitRoot parameterCoord atTop escapingParameters) :
    AnalyticOnNhd ℂ parameterCoord U := by
  -- BEGIN PROOF
  exact (Complex.analyticOnNhd_iff_differentiableOn ho).mpr ((hl.mono hu).differentiableOn he ho)
  -- END PROOF

end LeanLibrary.ParameterAnalyticity
