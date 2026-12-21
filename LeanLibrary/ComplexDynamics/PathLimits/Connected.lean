module

public import LeanLibrary.ComplexDynamics.PathLimits.Hausdorff
public import Mathlib.Topology.MetricSpace.Closeds

/-! PathLimits — Connected. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PathLimits

open Complex Function Set Filter Metric Topology

open TopologicalSpace LeanLibrary.JuliaPassage
open LeanLibrary.DecreasingContinua
local notation "J" => unitInterval
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {S T : Set ℂ} {x y : ℂ} {r : ℝ}

theorem connected {F : ℕ → NonemptyCompacts ℂ} {U : NonemptyCompacts ℂ}
    (hf : Tendsto F atTop (𝓝 U)) (hc : ∀ i, IsPreconnected (F i : Set ℂ)) :
    IsPreconnected (U : Set ℂ) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B ha hb hi hd
  have he : Disjoint ((U : Set ℂ) ∩ A) ((U : Set ℂ) ∩ B) := by
    refine disjoint_left.mpr fun x hp hq => ?_
    have : x ∈ (U : Set ℂ) ∩ (A ∩ B) := ⟨hp.1,hp.2,hq.2⟩
    rw [hd] at this
    exact this
  have hu := U.isCompact.isClosed
  obtain ⟨V,W,hv,hw,h₁,h₂,hn⟩ := separate_closed (hu.inter ha) (hu.inter hb) he
  have hs : (U : Set ℂ) ⊆ V ∪ W := fun x hx =>
    (hi hx).imp (fun h => h₁ ⟨hx,h⟩) (fun h => h₂ ⟨hx,h⟩)
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h.2
  obtain ⟨v,hv',ht⟩ := attain hf hx
  obtain ⟨w,hw',ht'⟩ := attain hf hy
  have hV := hv.mem_nhds (h₁ ⟨hy,(hi hy).resolve_right hy'⟩)
  have hW := hw.mem_nhds (h₂ ⟨hx,(hi hx).resolve_left hx'⟩)
  have hU := NonemptyCompacts.isOpen_subsets_of_isOpen (hv.union hw)
  obtain ⟨i,hi',hv₀,hw₀⟩ := ((hf.eventually (hU.mem_nhds (x := U) hs)).and
    ((ht'.eventually hV).and (ht.eventually hW))).exists
  rcases (hc i).subset_or_subset hv hw hn hi' with h|h
  · exact disjoint_left.mp hn (h (hv' i)) hw₀
  · exact disjoint_left.mp hn hv₀ (h (hw' i))

theorem select (ht : IsCompact T) (hc : ∀ n, Continuous (P n))
    (hb : ∀ n t, P n t ∈ T) :
    ∃ (d : ℕ → ℕ) (S : Set ℂ), Tendsto d atTop atTop ∧ S ⊆ T ∧ Limit (P ∘ d) S := by
  let F : ℕ → NonemptyCompacts ℂ := fun n =>
    ⟨⟨range (P n),isCompact_range (hc n)⟩,range_nonempty _⟩
  have hm (n) : (F n : Set ℂ) ⊆ T := range_subset_iff.mpr (hb n)
  obtain ⟨U,hu,d,hd,he⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact ht).tendsto_subseq
    (x := F) hm
  refine ⟨d,U,hd.tendsto_atTop,hu,U.isCompact,
    connected he (fun i => isPreconnected_range (hc _)),?_,?_⟩
  · intro l hl t
    exact upper (he.comp hl)
      (v := fun i => P (d (l i)) (t i)) (fun _ => mem_range_self _)
  · intro x hx
    obtain ⟨v,hv,hv'⟩ := attain he hx
    change ∀ n, ∃ t, P (d n) t = v n at hv
    choose t ht' using hv
    exact ⟨t,hv'.congr (fun n => (ht' n).symm)⟩

end LeanLibrary.PathLimits
