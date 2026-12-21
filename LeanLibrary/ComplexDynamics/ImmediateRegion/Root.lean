module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Defs

public section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem half_root {R : ℝ} {G : ℂ → ℂ} {c : ℂ} (ho : IsOpen (halfDomain R))
    (hs : IsSimplyConnected (halfDomain R)) (hg : DifferentiableOn ℂ G (halfDomain R))
    (hn : ∀ z ∈ halfDomain R, G z ≠ c) :
    ∃ B, DifferentiableOn ℂ B (halfDomain R) ∧ ∀ z ∈ halfDomain R, quadraticMap c (B z) = G z := by
  -- BEGIN PROOF
  have hne : (0 : ℂ) ∉ (fun z => G z - c) '' halfDomain R := by
    rintro ⟨z, hz, he⟩
    exact hn z hz (sub_eq_zero.mp he)
  obtain ⟨B, hB, he⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hs ho (hg.sub_const c) hne two_ne_zero
  refine ⟨B, hB, fun z hz => ?_⟩
  have hz' : B z ^ 2 = G z - c := he hz
  rw [quadraticMap_def, hz', sub_add_cancel]
  -- END PROOF

end LeanLibrary.ImmediateRegion
