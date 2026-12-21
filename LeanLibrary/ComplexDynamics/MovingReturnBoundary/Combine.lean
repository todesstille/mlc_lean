module

public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Defs

public section

namespace LeanLibrary.MovingReturnBoundary

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.RayAvoidance
open LeanLibrary.ClosedRay LeanLibrary.CharacteristicGap LeanLibrary.InnerDirections LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn LeanLibrary.GapParameters LeanLibrary.AngularWindows LeanLibrary.QuadraticDegree

theorem four_avoid {c x y : ℂ} {a b : ℝ} {m : ℕ} {K : Set ℂ}
    (hk : IsCompact K) (hn : Disjoint K (FourEnds c a b m x y))
    (ha : Avoidance c (direction a) x) (hb : Avoidance c (direction b) x)
    (hl : Avoidance c (direction (leftInner a b m)) y)
    (hr : Avoidance c (direction (rightInner a b m)) y) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ v w : ℂ, ∀ V : Set ℂ, MarkedReturn d a b m v w V →
      Disjoint K (FourEnds d a b m v w) := by
  -- BEGIN PROOF
  simp only [FourEnds, Set.disjoint_union_right] at hn
  obtain ⟨⟨hna, hnb⟩, hnl, hnr⟩ := hn
  filter_upwards [ha K hk hna, hb K hk hnb, hl K hk hnl, hr K hk hnr] with d hA hB hL hR
  intro v w V h
  simp only [FourEnds, Set.disjoint_union_right]
  exact ⟨⟨hA v h.gap.landing.left.landing, hB v h.gap.landing.right.landing⟩,
    hL w h.piece.left.landing, hR w h.piece.right.landing⟩
  -- END PROOF

end LeanLibrary.MovingReturnBoundary
