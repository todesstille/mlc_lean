module

public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Continuous
public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Match
public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Descend
public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Shift
public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Bound

public section
noncomputable section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

variable {R : ℝ} {c : ℂ} {A : Set ℂ} {P f G : ℂ → ℂ}

theorem region_pullback (h : WholeRegion c A) (hn : c ∉ A)
    (hp : ContinuousOn P (halfDomain R)) (hi : MapsTo P (halfDomain R) (halfDomain R))
    (hf : ContinuousOn f (halfDomain R)) (ha : MapsTo f (halfDomain R) A)
    (hg : DifferentiableOn ℂ G (halfDomain R)) (hb : MapsTo G (halfDomain R) A)
    (m : ℕ) (he : ∀ z ∈ halfDomain R, G (P z) = (quadraticMap c)^[m] (f z)) :
    ThroughRegion R A P f := by
  induction m generalizing f with
  | zero => exact ⟨G,hg,hb,he⟩
  | succ m ih =>
    have ht := ih (f := quadraticMap c ∘ f) (continuous_quadratic hf) (h.forward.comp ha)
      (shift_equation he)
    obtain ⟨H,hd,hm,⟨w,hw,hw'⟩,hq⟩ := one_less h hn hi ha ht
    exact ⟨H,hd,hm,match_branch h hn hp hi hf ha hd.continuousOn hw hw' hq⟩

end LeanLibrary.HalfPlanePullback
