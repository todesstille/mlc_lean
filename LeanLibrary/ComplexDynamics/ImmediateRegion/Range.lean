module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Defs

public section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem lift_in_region {R : ℝ} {c w : ℂ} {A : Set ℂ} {H G : ℂ → ℂ} (h : WholeRegion c A)
    (hs : IsConnected (halfDomain R)) (hw : w ∈ halfDomain R) (ha : H w ∈ A)
    (hh : ContinuousOn H (halfDomain R)) (hg : MapsTo G (halfDomain R) A)
    (he : ∀ z ∈ halfDomain R, quadraticMap c (H z) = G z)
    (hi : (quadraticMap c) ⁻¹' interior (filled c) ⊆ interior (filled c)) :
    MapsTo H (halfDomain R) A := by
  -- BEGIN PROOF
  have hsub : H '' halfDomain R ⊆ interior (filled c) := by
    rintro z ⟨t, ht, rfl⟩
    apply hi
    change quadraticMap c (H t) ∈ interior (filled c)
    rw [he t ht]
    exact h.inside (hg ht)
  have hA := h.maximal (H '' halfDomain R) (hs.isPreconnected.image H hh) hsub
    ⟨H w, mem_image_of_mem H hw, ha⟩
  exact fun z hz => hA (mem_image_of_mem H hz)
  -- END PROOF

end LeanLibrary.ImmediateRegion
