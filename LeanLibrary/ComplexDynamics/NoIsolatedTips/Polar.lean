module

public import LeanLibrary.ComplexDynamics.NoIsolatedTips.Defs

public section

namespace LeanLibrary.NoIsolatedTips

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
open LeanLibrary.FarTipLimit
open LeanLibrary.AngleItinerary
open LeanLibrary.ItineraryCriterion
open LeanLibrary.CharacteristicGap LeanLibrary.OrientedSectors LeanLibrary.ExteriorSector
open LeanLibrary.SectorProbe LeanLibrary.SectorCoordinates
open LeanLibrary.OutsideGap
open LeanLibrary.OrbitCut LeanLibrary.ClosedRay LeanLibrary.SectorDoubling
open LeanLibrary.GapParameters
open LeanLibrary.GapComponent
open LeanLibrary.RayOrder
open LeanLibrary.ClosedParameters
open LeanLibrary.WindowFrontier
open LeanLibrary.TraceSeparator
open LeanLibrary.WindowLogarithm
open LeanLibrary.CommonParameterTip

theorem polar_disk {z : ℂ} {r : ℝ} :
    (fun p : ℝ × ℂ => z + p.1 • p.2) '' (Ioo 0 r ×ˢ sphere (0:ℂ) 1) =
      ball z r \ {z} := by
  -- BEGIN PROOF
  apply Subset.antisymm
  · rintro w ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have ht0 : 0 < t := ht.1
    have hd : dist (z + t • u) z = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.mp hu,
        Real.norm_of_nonneg ht0.le, mul_one]
    refine ⟨mem_ball.mpr (hd.trans_lt ht.2), ?_⟩
    intro hz
    have hz' : z + t • u = z := mem_singleton_iff.mp hz
    rw [hz', dist_self] at hd
    exact ht0.ne hd
  · intro w hw
    have hn : 0 < ‖w - z‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hw.2 (mem_singleton_iff.mpr he))
    have hr : ‖w - z‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hw.1
    refine ⟨(‖w - z‖, ‖w - z‖⁻¹ • (w - z)), ⟨⟨hn, hr⟩, ?_⟩, ?_⟩
    · apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · change z + ‖w - z‖ • (‖w - z‖⁻¹ • (w - z)) = w
      rw [smul_inv_smul₀ hn.ne', add_comm z, sub_add_cancel]
  -- END PROOF

end LeanLibrary.NoIsolatedTips
