module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem injective_circle {p : ℕ} {b : ℂ} {F : ℂ → ℂ} (hp : 0 < p) (h : Extends p b F)
    (hu : ∀ {c z w : ℂ}, NeutralReturn p c z → NeutralReturn p c w →
      value p (c,z) = value p (c,w)) :
    InjOn F (sphere 0 1) := by
  -- BEGIN PROOF
  intro l hl m hm hF
  have hl₁ : ‖l‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hl
  have hm₁ : ‖m‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hm
  obtain ⟨z, hz, _, _⟩ := h.boundary l hl₁
  obtain ⟨w, hw, _, _⟩ := h.boundary m hm₁
  rw [← hF] at hw
  have hnz : NeutralReturn p (F l) z := ⟨hp, hz.fixed, by simpa only [hz.mult] using hl₁⟩
  have hnw : NeutralReturn p (F l) w := ⟨hp, hw.fixed, by simpa only [hw.mult] using hm₁⟩
  exact hz.mult.symm.trans ((hu hnz hnw).trans hw.mult)
  -- END PROOF

end LeanLibrary.ClosedComponents
