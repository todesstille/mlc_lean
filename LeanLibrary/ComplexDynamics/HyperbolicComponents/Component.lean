module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem component_bijective {p : ℕ} {c : ℂ} (hc : c ∈ locus p) {s : disk → locus p}
    (he : ∀ y, projection p (s y) = y)
    (hm : ∀ y, s y ∈ connectedComponent (⟨c,hc⟩ : locus p))
    (hl : ∀ z ∈ connectedComponent (⟨c,hc⟩ : locus p), s (projection p z) = z) :
    BijOn (mu p) (region p c) disk := by
  -- BEGIN PROOF
  rw [region, connectedComponentIn_eq_image hc]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact mu_mem p x.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hproj : projection p x = projection p y := Subtype.ext hxy
    have hsection := congrArg s hproj
    rw [hl x hx, hl y hy] at hsection
    exact congrArg Subtype.val hsection
  · intro l hlDisk
    let y : disk := ⟨l, hlDisk⟩
    exact ⟨(s y).val, ⟨s y, hm y, rfl⟩, congrArg Subtype.val (he y)⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
