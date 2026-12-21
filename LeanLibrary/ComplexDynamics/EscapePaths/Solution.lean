module

public import LeanLibrary.ComplexDynamics.EscapePaths.Monodromy

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {f : ℂ → ℂ}

/-- Any lifted holomorphic family of first exits is holomorphic. -/
theorem Sheet.analytic_solution (s : Sheet F D) (ho : IsOpen S)
    (hf : AnalyticOnNhd ℂ f S) (hg : ContinuousOn g S)
    (h : ∀ t ∈ S, g t ∈ Fiber F D (f t) k) (hm : ∀ t ∈ S, f t ∉ D) :
    AnalyticOnNhd ℂ g S := by
  apply DifferentiableOn.analyticOnNhd _ ho
  intro t ht
  have hex : Exit F D k (g t) := ⟨(h t ht).1,by rw [(h t ht).2]; exact hm t ht⟩
  have hn := hex.simple s
  have hd := (s.analytic hex.before le_rfl).hasStrictDerivAt
  have hh := (hd.to_localInverse hn).hasDerivAt.differentiableAt
  rw [(h t ht).2] at hh
  apply DifferentiableAt.differentiableWithinAt
  apply (hh.comp t (hf _ ht).differentiableAt).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht,(hg.continuousAt (ho.mem_nhds ht)).eventually
    (hd.eventually_left_inverse hn)] with z hz h'
  rw [comp_apply,← (h z hz).2]
  exact h'.symm

/-- Global solution on a convex chart. In particular this applies to
the logarithmic half-plane of large target values. -/
theorem Sheet.solve (s : Sheet F D) (d : DisksAt F D 1)
    (ho : IsOpen S) (hc : Convex ℝ S) (hf : AnalyticOnNhd ℂ f S)
    (hm : ∀ t ∈ S, f t ∉ D) (hu : u ∈ S) (hv : v ∈ Fiber F D (f u) k) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g S ∧ g u = v ∧ ∀ t ∈ S, g t ∈ Fiber F D (f t) k := by
  classical
  let : ContractibleSpace S := hc.contractibleSpace ⟨u,hu⟩
  let : LocallyPathConnectedSpace S := ho.locallyPathConnectedSpace
  let φ : C(S,ℂ) := ⟨S.domRestrict f,continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  have he : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hm u hu⟩
  obtain ⟨G,⟨h0,hG⟩,_⟩ := s.monodromy d φ (fun t => hm _ t.property) ⟨u,hu⟩
    ⟨v,hv.1,he.simple s⟩ hv.2
  let g (t : ℂ) := if ht : t ∈ S then (G ⟨t,ht⟩).val else 0
  have hg (t : ℂ) (ht : t ∈ S) : g t = (G ⟨t,ht⟩).val := dite_eq_left ht
  have h : ∀ t ∈ S, g t ∈ Fiber F D (f t) k := by
    intro t ht
    rw [hg _ ht]
    exact ⟨(G ⟨t,ht⟩).property.1,congrFun hG ⟨t,ht⟩⟩
  refine ⟨g,s.analytic_solution ho hf ?_ h hm,(hg u hu).trans (congrArg Subtype.val h0),h⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [show S.domRestrict g = Subtype.val ∘ G from funext fun t => hg t t.property]
  exact continuous_subtype_val.comp G.continuous

end LeanLibrary.EscapePaths
