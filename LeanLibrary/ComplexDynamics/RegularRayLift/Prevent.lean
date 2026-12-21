module

public import LeanLibrary.ComplexDynamics.RegularRayLift.Defs

public section

namespace LeanLibrary.RegularRayLift

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalEscape

theorem stay_on_sheet {f : ℂ → ℂ} {γ : ℝ → ℂ} {y x : ℂ} {b r δ : ℝ}
    (hc : ContinuousOn γ (Ioi 0)) (hb : γ b ∈ ball y r)
    (hs : ∀ z ∈ sphere y r, δ < dist (f z) x)
    (hf : ∀ t : ℝ, 0 < t → t ≤ b → f (γ t) ∈ ball x δ) :
    ∀ t : ℝ, 0 < t → t ≤ b → γ t ∈ ball y r := by
  -- BEGIN PROOF
  intro t ht htb
  by_contra hn
  obtain ⟨s, hs', hγ⟩ := cross_sphere hc ht htb hn hb
  have h₁ := hs (γ s) hγ
  have h₂ := mem_ball.mp (hf s (ht.trans_le hs'.1) hs'.2)
  exact (not_lt_of_ge h₁.le) h₂
  -- END PROOF

end LeanLibrary.RegularRayLift
