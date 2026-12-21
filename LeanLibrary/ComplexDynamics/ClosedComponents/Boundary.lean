module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem boundary_parameter {p : ℕ} {b c l : ℂ} {F : ℂ → ℂ} (hp : 0 < p) (h : Extends p b F)
    (hc : c ∈ closure (region p b)) (hl : ‖l‖ = 1) (he : Realizes p c l)
    (hn : c ∉ locus p)
    (hu : ∀ {z w : ℂ}, NeutralReturn p c z → NeutralReturn p c w →
      value p (c,z) = value p (c,w)) : F l = c := by
  -- BEGIN PROOF
  have hfront : c ∈ frontier (region p b) :=
    ⟨hc, fun hi => hn (h.inside.locus_subset (interior_subset hi))⟩
  have hball : c ∈ F '' sphere (0 : ℂ) 1 := h.circle.symm ▸ hfront
  obtain ⟨u, hus, huc⟩ := hball
  have hunorm : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hus
  obtain ⟨w, hw, _, _⟩ := h.boundary u hunorm
  have hland : Landing p b c w u := huc ▸ hw
  obtain ⟨z, hz, hv⟩ := he
  have hfix : (quadraticMap c)^[p] z = z := by
    rw [← hz]
    exact Function.iterate_minimalPeriod
  have hz' : NeutralReturn p c z := ⟨hp, hfix, by rw [hv, hl]⟩
  have hw' : NeutralReturn p c w := ⟨hp, hland.fixed, by rw [hland.mult, hunorm]⟩
  have hlu : l = u := hv.symm.trans ((hu hz' hw').trans hland.mult)
  rw [hlu]
  exact huc
  -- END PROOF

end LeanLibrary.ClosedComponents
