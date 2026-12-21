module

public import LeanLibrary.ComplexDynamics.SheetDescent.Defs

public section

namespace LeanLibrary.SheetDescent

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

theorem sheet_overlap {U V : Set ℂ} {u c : ℂ} {a b : ℝ} {F G : ℂ × ℝ → ℂ}
    (hf : Sheet U u a F) (hg : Sheet V u b G) (hc : c ∈ U) (hc' : c ∈ V)
    (he : ∀ t : ℝ, a < t → b < t → quadraticMap c (F (c,t)) = quadraticMap c (G (c,t))) :
    ∀ t : ℝ, a < t → b < t → F (c,t) = G (c,t) := by
  -- BEGIN PROOF
  let q := max (max a b) (potential c 0) + 1
  have hq : max (max a b) (potential c 0) < q := by
    dsimp [q]
    linarith
  obtain ⟨hq₁, hq₂⟩ := max_lt_iff.mp hq
  obtain ⟨hqa, hqb⟩ := max_lt_iff.mp hq₁
  have hEq : EqOn (fun t : ℝ => F (c, t)) (fun t : ℝ => G (c, t)) (Ioi (max a b)) := by
    refine same_sign isPreconnected_Ioi
      ((sheet_time hf hc).mono (Ioi_subset_Ioi (le_max_left a b)))
      ((sheet_time hg hc').mono (Ioi_subset_Ioi (le_max_right a b)))
      (fun t ht => hf.nonzero c hc t (max_lt_iff.mp ht).1)
      (fun t ht => ?_) (show q ∈ Ioi (max a b) from hq₁) ?_
    · have h := he t (max_lt_iff.mp ht).1 (max_lt_iff.mp ht).2
      simpa only [quadraticMap_def, add_left_inj] using h
    · exact (hf.matchHigh c hc q hqa hq₂).trans (hg.matchHigh c hc' q hqb hq₂).symm
  exact fun t ht htb => hEq (max_lt_iff.mpr ⟨ht, htb⟩ : t ∈ Ioi (max a b))
  -- END PROOF

end LeanLibrary.SheetDescent
