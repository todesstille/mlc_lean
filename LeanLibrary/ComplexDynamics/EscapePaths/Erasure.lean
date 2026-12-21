module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualArc

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

local notation "J" => unitInterval
variable {α : Type*} [MetricSpace α] {γ : J → α} {K : Set J} {a b : J}

/-- Times retained after erasing loops. Only an interval with equal
endpoint values is allowed to disappear. -/
structure Retained (γ : J → α) (K : Set J) : Prop where
  closed : IsClosed K
  start : 0 ∈ K
  stop : 1 ∈ K
  gap : ∀ a ∈ K, ∀ b ∈ K, a < b → (∀ t ∈ K, t ≤ a ∨ b ≤ t) → γ a = γ b

omit [MetricSpace α] in
theorem Retained.intermediate (h : Retained γ K) {g : J → ℝ} (hc : ContinuousOn g K)
    (he : ∀ x ∈ K, ∀ y ∈ K, γ x = γ y → g x = g y)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≤ b) {r : ℝ} (hu : g a ≤ r) (hv : r ≤ g b) :
    ∃ t ∈ K ∩ Icc a b, g t = r := by
  by_contra! hne
  let L := K ∩ Icc a b
  have hk : IsCompact L := (h.closed.inter isClosed_Icc).isCompact
  have hm := hc.mono (show L ⊆ K from inter_subset_left)
  obtain ⟨x,⟨hx,hxr⟩,hmax⟩ :=
    (hm.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hk r).exists_isMaxOn
      ⟨a,⟨ha,left_mem_Icc.mpr hab⟩,hu⟩ continuous_id.continuousOn
  have hx' : g x < r := lt_of_le_of_ne hxr (hne _ hx)
  have hh : IsCompact (L ∩ Ici x) := hk.inter_right isClosed_Ici
  obtain ⟨y,⟨⟨hy,hxy⟩,hyr⟩,hmin⟩ :=
    ((hm.mono inter_subset_left).upperSemicontinuousOn.isCompact_inter_preimage_Ici hh r).exists_isMinOn
      ⟨b,⟨⟨hb,right_mem_Icc.mpr hab⟩,hx.2.2⟩,hv⟩ continuous_id.continuousOn
  have hr : r ≤ g y := hyr
  have hxy' : x < y := lt_of_le_of_ne hxy (fun e => hx'.not_ge (e.symm ▸ hr))
  refine hx'.not_ge ((he x hx.1 y hy.1 (h.gap x hx.1 y hy.1 hxy' ?_)).symm ▸ hr)
  intro z hz
  by_cases hv' : z ≤ x
  · exact Or.inl hv'
  right
  by_contra hn
  have hz' : z ∈ L := ⟨hz,hx.2.1.trans (le_of_not_ge hv'),(le_of_not_ge hn).trans hy.2.2⟩
  rcases le_total (g z) r with hl|hl
  · exact hv' (hmax (show z ∈ _ from ⟨hz',hl⟩))
  exact hn (hmin (show z ∈ _ from ⟨⟨hz',le_of_not_ge hv'⟩,hl⟩))


omit [MetricSpace α] in
theorem Retained.erase (h : Retained γ K) (ha : a ∈ K) (hb : b ∈ K) (he : γ a = γ b) :
    Retained γ (K ∩ (Iic a ∪ Ici b)) := by
  refine ⟨h.closed.inter (isClosed_Iic.union isClosed_Ici),
    ⟨h.start,Or.inl (unitInterval.nonneg _)⟩,⟨h.stop,Or.inr (unitInterval.le_one _)⟩,?_⟩
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ hxy hg
  by_cases hu : y ≤ a
  · apply h.gap _ hx _ hy hxy
    intro t ht
    rcases le_total y t with ht'|ht'
    · exact Or.inr ht'
    exact hg t ⟨ht,Or.inl (ht'.trans hu)⟩
  by_cases hv : b ≤ x
  · apply h.gap _ hx _ hy hxy
    intro t ht
    rcases le_total t x with ht'|ht'
    · exact Or.inl ht'
    exact hg t ⟨ht,Or.inr (hv.trans ht')⟩
  have hx'' : x ≤ a := hx'.resolve_right hv
  have hy'' : b ≤ y := hy'.resolve_left hu
  rw [le_antisymm hx'' ((hg a ⟨ha,Or.inl le_rfl⟩).resolve_right hu),
    le_antisymm ((hg b ⟨hb,Or.inr le_rfl⟩).resolve_left hv) hy'',he]

theorem retained_minimal (hc : Continuous γ) :
    ∃ K : Set J, Retained γ K ∧
      ∀ a ∈ K, ∀ b ∈ K, γ a = γ b → ∀ t ∈ K, t ≤ a ∨ b ≤ t := by
  have h₀ : Retained γ univ := by
    refine ⟨isClosed_univ,mem_univ _,mem_univ _,?_⟩
    intro x _ y _ hxy he
    obtain ⟨z,hz,hz'⟩ := exists_between hxy
    exact False.elim ((he z (mem_univ _)).elim hz.not_ge hz'.not_ge)
  let A := {L : Set J | Retained γ L}
  suffices hh : ∃ K ⊆ (univ : Set J), Minimal (fun x => x ∈ A) K by
    obtain ⟨K,_,h⟩ := hh
    have hu : Retained γ K := h.prop
    exact ⟨K,hu,fun _ ha _ hb he _ ht =>
      ((show K ⊆ _ from h.le_of_le (hu.erase ha hb he) inter_subset_left) ht).2⟩
  apply zorn_superset_nonempty A _ univ h₀
  intro c hsub hchain hne
  let L := ⋂ i : c, i.val
  have h (i : c) : Retained γ i.val := hsub i.property
  refine ⟨L,⟨isClosed_iInter fun i => (h i).closed,
    mem_iInter.mpr fun i => (h i).start,mem_iInter.mpr fun i => (h i).stop,?_⟩,
    fun i hi => iInter_subset (fun j : c => j.val) ⟨i,hi⟩⟩
  intro x hx y hy hxy hg
  by_contra hn
  let r := dist (γ x) (γ y) / 2
  have hp := dist_pos.mpr hn
  let g (t : J) := dist (γ x) (γ t)
  have hc' : Continuous g := continuous_const.dist hc
  let S (i : c) := (i.val ∩ Icc x y) ∩ {t | g t = r}
  have hh (i : c) : IsClosed (S i) :=
    ((h i).closed.inter isClosed_Icc).inter (isClosed_eq hc' continuous_const)
  have hs (i : c) : (S i).Nonempty := by
    have he (u : J) (_ : u ∈ i.val) (v : J) (_ : v ∈ i.val) (he : γ u = γ v) :
        g u = g v := by simp only [g,he]
    obtain ⟨t,ht,ht'⟩ := (h i).intermediate hc'.continuousOn he (mem_iInter.mp hx i)
      (mem_iInter.mp hy i) hxy.le (r := r)
      (by simp only [g,dist_self,r]; linarith) (by unfold g r; linarith)
    exact ⟨t,ht,ht'⟩
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    rcases hchain.total i.property j.property with hu|hu
    · exact ⟨i,le_rfl,inter_subset_inter_left _ (inter_subset_inter_left _ hu)⟩
    · exact ⟨j,inter_subset_inter_left _ (inter_subset_inter_left _ hu),le_rfl⟩
  let _ : Nonempty c := hne.to_subtype
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hs (fun i => (hh i).isCompact) hh
  have ht' : t ∈ L := mem_iInter.mpr fun i => (mem_iInter.mp ht i).1.1
  obtain ⟨i⟩ := ‹Nonempty c›
  obtain ⟨⟨_,hx',hy'⟩,he⟩ := mem_iInter.mp ht i
  change dist (γ x) (γ t) = dist (γ x) (γ y) / 2 at he
  rcases hg _ ht' with hu|hu
  · rw [le_antisymm hu hx',dist_self] at he; linarith
  rw [le_antisymm hy' hu] at he; linarith

end LeanLibrary.EscapePaths
