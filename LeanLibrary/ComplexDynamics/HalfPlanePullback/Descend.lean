module

public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Defs

public section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

theorem one_less {R : ℝ} {A : Set ℂ} {c : ℂ} {P f : ℂ → ℂ}
    (h : WholeRegion c A) (hn : c ∉ A) (hi : MapsTo P (halfDomain R) (halfDomain R))
    (ha : MapsTo f (halfDomain R) A) (ht : ThroughRegion R A P (quadraticMap c ∘ f)) :
    ∃ H, DifferentiableOn ℂ H (halfDomain R) ∧ MapsTo H (halfDomain R) A ∧
      (∃ w ∈ halfDomain R, H (P w) = f w) ∧
      ∀ z ∈ halfDomain R, quadraticMap c (H (P z)) = quadraticMap c (f z) := by
  -- BEGIN PROOF
  obtain ⟨G, hG, hGA, hEq⟩ := ht
  obtain ⟨w, hw⟩ := (domain_data R).2.1.nonempty
  obtain ⟨H, hH, hHA, hHw, hh⟩ :=
    region_step h hn (hi hw) (ha hw) hG hGA (hEq w hw)
  refine ⟨H, hH, hHA, ⟨w, hw, hHw⟩, ?_⟩
  intro z hz
  exact (hh (P z) (hi hz)).trans (hEq z hz)
  -- END PROOF

end LeanLibrary.HalfPlanePullback
