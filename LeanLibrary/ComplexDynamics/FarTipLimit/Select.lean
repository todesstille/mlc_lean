module

public import LeanLibrary.ComplexDynamics.FarTipLimit.Defs

public section

namespace LeanLibrary.FarTipLimit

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
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization
open LeanLibrary.ParameterLevels
open LeanLibrary.DecreasingContinua
open LeanLibrary.MandelbrotConnected
open LeanLibrary.DynamicalRays LeanLibrary.FiniteClusterLimit LeanLibrary.BottcherUniqueness LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions LeanLibrary.ParabolicRoots LeanLibrary.PeriodicLanding
open LeanLibrary.ParameterRays
open LeanLibrary.UpperRayContinuity
open LeanLibrary.UpperRayBarrier
open LeanLibrary.ParabolicRayLimit
open LeanLibrary.RationalLanding LeanLibrary.PeriodicDirections
open LeanLibrary.PeriodicParameterLanding
open LeanLibrary.RightRoot
open LeanLibrary.DeepApproximation
open LeanLibrary.HighRayAnalyticity
open LeanLibrary.HighRayLevels
open LeanLibrary.RaySheet
open LeanLibrary.SheetRoot
open LeanLibrary.OrientedSheet
open LeanLibrary.SheetDescent
open LeanLibrary.RayFamilyDescent
open LeanLibrary.RayAgreement
open LeanLibrary.CompleteRays
open LeanLibrary.FarParameter
open LeanLibrary.FarSeparation
open LeanLibrary.FarLanding
open LeanLibrary.FiniteRayCuts
open LeanLibrary.FreeComponents
open LeanLibrary.RayNormalFamily
open LeanLibrary.FreeLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.MultiplierComparison LeanLibrary.AnalyticLanding
open LeanLibrary.FreePeriodicReturn
open LeanLibrary.FreeRepulsion
open LeanLibrary.FixedRayCycle
open LeanLibrary.FreePortrait
open LeanLibrary.HighRayError
open LeanLibrary.FarAsymptotic
open LeanLibrary.SlitEstimate

theorem root_limit {x : ℝ → ℂ} {a u : ℂ} (ha : 0 < (u*a).re)
    (hl : Tendsto (fun H => x H ^ 2) atTop (𝓝 (a^2)))
    (hs : ∀ᶠ H in atTop, (u*a).re ≤ ‖x H + a‖) :
    Tendsto x atTop (𝓝 a) := by
  -- BEGIN PROOF
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun H => ‖x H ^ 2 - a ^ 2‖ / (u * a).re) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_iff_norm_sub_tendsto_zero.mp hl).div_const (u * a).re
  refine tendsto_const_nhds.squeeze' hlim (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hs] with H hH
  apply (le_div_iff₀ ha).mpr
  calc
    ‖x H - a‖ * (u * a).re ≤ ‖x H - a‖ * ‖x H + a‖ :=
      mul_le_mul_of_nonneg_left hH (norm_nonneg _)
    _ = ‖x H ^ 2 - a ^ 2‖ := by
      rw [← norm_mul]
      congr 1
      ring
  -- END PROOF

end LeanLibrary.FarTipLimit
