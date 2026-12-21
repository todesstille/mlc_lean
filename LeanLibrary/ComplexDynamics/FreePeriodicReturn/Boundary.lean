module

public import LeanLibrary.ComplexDynamics.FreePeriodicReturn.Defs

public section

namespace LeanLibrary.FreePeriodicReturn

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

theorem full_boundary {c u x : ℂ} (hl : FullLands c u x)
    (hh : ∀ t : ℝ, 0 < t → potential c (fullRay c u t) = t) :
    x ∈ Dynamics.juliaSet (quadraticMap c) := by
  -- BEGIN PROOF
  have hp := continuous_potential c
  change Tendsto (fullRay c u) (𝓝[>] (0 : ℝ)) (𝓝 x) at hl
  have hlim : Tendsto (fun t => potential c (fullRay c u t)) (𝓝[>] (0 : ℝ))
      (𝓝 (potential c x)) :=
    (hp.tendsto x).comp hl
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have he : (id : ℝ → ℝ) =ᶠ[𝓝[>] (0 : ℝ)] (fun t => potential c (fullRay c u t)) :=
    ht.mono fun t ht' => (hh t ht').symm
  have hzero := tendsto_nhds_unique hlim
    (Tendsto.congr' he (tendsto_id.mono_left nhdsWithin_le_nhds))
  rw [← boundary_eq_julia, juliaBoundary, frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (potential_zero.mp hzero), mem_closure_of_tendsto hl ?_⟩
  filter_upwards [ht] with t ht'
  intro hm
  exact ht'.ne' ((hh t ht').symm.trans (potential_zero.mpr hm))
  -- END PROOF

end LeanLibrary.FreePeriodicReturn
