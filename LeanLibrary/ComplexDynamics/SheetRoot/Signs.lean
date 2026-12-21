module

public import LeanLibrary.ComplexDynamics.SheetRoot.Defs

public section

namespace LeanLibrary.SheetRoot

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

theorem same_sign {S : Set ℝ} {f g : ℝ → ℂ} {a : ℝ}
    (hs : IsPreconnected S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hn : ∀ t ∈ S, f t ≠ 0) (he : ∀ t ∈ S, f t ^ 2 = g t ^ 2)
    (ha : a ∈ S) (hi : f a = g a) : EqOn f g S := by
  -- BEGIN PROOF
  intro b hb
  by_contra hne
  have hbneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (he b hb)).resolve_left hne
  have hfirst : ‖f a - g a‖ ≤ ‖f a + g a‖ := by
    rw [hi, sub_self, norm_zero]
    exact norm_nonneg _
  have hlast : ‖f b + g b‖ ≤ ‖f b - g b‖ := by
    rw [hbneg, neg_add_cancel, norm_zero]
    exact norm_nonneg _
  obtain ⟨t, ht, hnorm⟩ :=
    hs.intermediate_value₂ ha hb (hf.sub hg).norm (hf.add hg).norm hfirst hlast
  change ‖f t - g t‖ = ‖f t + g t‖ at hnorm
  have hsub : ‖f t - g t‖ = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he t ht) with h | h
    · simp [h]
    · simpa only [h, neg_add_cancel, norm_zero] using hnorm
  have hsum : f t + g t = 0 := norm_eq_zero.mp (hnorm.symm.trans hsub)
  have heq : f t = g t := sub_eq_zero.mp (norm_eq_zero.mp hsub)
  rw [← heq, ← two_mul] at hsum
  exact (mul_ne_zero two_ne_zero (hn t ht)) hsum
  -- END PROOF

end LeanLibrary.SheetRoot
