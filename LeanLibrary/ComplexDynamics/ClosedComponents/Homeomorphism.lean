module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem compact_homeomorph {S T : Set ℂ} {F : ℂ → ℂ} (hs : IsCompact S)
    (hc : ContinuousOn F S) (hi : InjOn F S) (he : F '' S = T) :
    ∃ e : S ≃ₜ T, ∀ x : S, (e x : ℂ) = F x := by
  -- BEGIN PROOF
  have hm : MapsTo F S T := fun _ hx => he ▸ mem_image_of_mem F hx
  have hb : BijOn F S T := ⟨hm, hi, he.ge⟩
  let e := hb.equiv F
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have hcont : Continuous e := by
    change Continuous (fun x : S => (⟨F x, hm x.property⟩ : T))
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := e), fun _ => rfl⟩
  -- END PROOF

end LeanLibrary.ClosedComponents
