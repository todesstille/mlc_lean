module

public import LeanLibrary.ComplexDynamics.OrientedSheet.Defs

public section

namespace LeanLibrary.OrientedSheet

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

theorem oriented_high {U : Set ℂ} {u c : ℂ} {a b : ℝ} {F G : ℂ × ℝ → ℂ}
    (hu : ‖u‖ = 1) (hg : RawRoot U a F G) (hc : c ∈ U)
    (he : ∀ t : ℝ, a/2 < t → potential c 0 < t → upperRay c u t ^ 2 = shiftedSheet F (c,t))
    (hb : a/2 < b) (hh : potential c 0 < b) (hi : G (c,b) = upperRay c u b) :
    ∀ t : ℝ, a/2 < t → potential c 0 < t → G (c,t) = upperRay c u t := by
  -- BEGIN PROOF
  let S := Ioi (max (a / 2) (potential c 0))
  have hs : IsPreconnected S := isPreconnected_Ioi
  have hp : ∀ t ∈ S, a / 2 < t ∧ potential c 0 < t := fun _ ht => max_lt_iff.mp ht
  have hmap : Continuous (fun t : ℝ => (c, t)) := continuous_const.prodMk continuous_id
  have hG : ContinuousOn (fun t : ℝ => G (c, t)) S :=
    hg.continuous.comp hmap.continuousOn (fun t ht => ⟨hc, (hp t ht).1⟩)
  have hR : ContinuousOn (upperRay c u) S := by
    intro t ht
    exact ((joint_upper hu (c, t) (hp t ht).2).comp
      (f := fun s : ℝ => (c, s)) hmap.continuousAt).continuousWithinAt
  have hEq : EqOn (fun t : ℝ => G (c, t)) (upperRay c u) S := by
    refine same_sign hs hG hR (fun t ht => hg.nonzero (c, t) ⟨hc, (hp t ht).1⟩)
      (fun t ht => ?_) (max_lt_iff.mpr ⟨hb, hh⟩) hi
    exact (hg.equation (c, t) ⟨hc, (hp t ht).1⟩).trans (he t (hp t ht).1 (hp t ht).2).symm
  exact fun t ht hpt => hEq (max_lt_iff.mpr ⟨ht, hpt⟩ : t ∈ S)
  -- END PROOF

end LeanLibrary.OrientedSheet
