module

public import LeanLibrary.ComplexDynamics.Tuning.FiberSums

/-! Any first defect requires two distinct primitive centers of the same exact period. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.CenterRootBijection

variable {c d w x z u v : ℂ} {m n k : ℕ} {α β : ℝ} {D J K : Set ℂ} {g : ℂ → ℂ}

theorem balance_alternative {S : Finset ℂ} {f : ℂ → ℕ} (hs : ∑ d ∈ S, f d = S.card)
    (ht : ∃ d ∈ S, f d ≠ 1) :
    (∃ d ∈ S, f d = 0) ∧ (∃ e ∈ S, 1 < f e) := by
  obtain ⟨d,hd,he⟩ := ht
  have hc : ∑ _ ∈ S, (1:ℕ) = S.card := by simp
  constructor
  · by_contra! h
    have hu : ∀ a ∈ S, 1 ≤ f a := fun a ha => Nat.pos_of_ne_zero (h a ha)
    exact (ne_of_lt (Finset.sum_lt_sum (f:=fun _ => 1) (g:=f) hu
      ⟨d,hd,lt_of_le_of_ne (hu d hd) (Ne.symm he)⟩)) (hc.trans hs.symm)
  · by_contra! h
    exact (ne_of_lt (Finset.sum_lt_sum (f:=f) (g:=fun _ => 1) h
      ⟨d,hd,lt_of_le_of_ne (h d hd) he⟩)) (hs.trans hc.symm)

def primitiveAt (n : ℕ) (d : ℂ) : Prop :=
  d ∈ centersAt n ∧ ∃ D, IsComponent n D ∧ d ∈ D ∧ ¬ IsSatellite n D

theorem exact_component (hn : 0 < n) (hd : d ∈ centersAt n) :
    ∃ D, IsComponent n D ∧ d ∈ D :=
  ⟨_,⟨d,center_locus hn hd,rfl⟩,mem_connectedComponentIn (center_locus hn hd)⟩

theorem Seed.defect_primitive (h : Seed α β m w J) (hn : 0 < n)
    (hprev : ∀ k < n, ∀ D, IsComponent k D → ∀ e ∈ closure D,
      ∃! c, StraightensTo α β m w c e)
    (hd : d ∈ centersAt n) (hb : (fiber α β m w d).ncard ≠ 1) : primitiveAt n d := by
  obtain ⟨D,hD,hi⟩ := exact_component hn hd
  refine ⟨hd,D,hD,hi,?_⟩
  rintro ⟨k,K,hk,hK,t,ht,hu⟩
  exact hb ((h.same_count hD (subset_closure hi) hu).trans
    (fiber_one_iff.mpr (hprev k hk K hK t ht)))

/-- A failure anywhere on a closed component forces a missing primitive
center and a different primitive center with multiple lifts. They have
one common exact period no larger than that of the initial component. -/
theorem Seed.primitive_defect (h : Seed α β m w J)
    (hD : IsComponent n D) (hd : d ∈ closure D) (hb : ¬ ∃! c, StraightensTo α β m w c d) :
    ∃ k, 0 < k ∧ k ≤ n ∧
      (∃ a, primitiveAt k a ∧ fiber α β m w a = ∅) ∧
      (∃ b, primitiveAt k b ∧ (fiber α β m w b).Nontrivial) := by
  classical
  let Bad (k : ℕ) := ∃ K, IsComponent k K ∧ ∃ z ∈ closure K, ¬ ∃! c, StraightensTo α β m w c z
  have hex : ∃ k, Bad k := ⟨n,D,hD,d,hd,hb⟩
  let k := Nat.find hex
  have hprev : ∀ l < k, ∀ K, IsComponent l K → ∀ e ∈ closure K, ∃! c, StraightensTo α β m w c e := by
    intro l hl A ha e he
    by_contra hf
    exact Nat.find_min hex hl ⟨A,ha,e,he,hf⟩
  obtain ⟨K,hK,t,ht,hb'⟩ := show Bad k from Nat.find_spec hex
  have hk := positive hK
  obtain ⟨a,ha,hp⟩ := center_exists hK
  let S := (finite_at hk).toFinset
  have hs : (S : Set ℂ) = centersAt k := (finite_at hk).coe_toFinset
  have hm (x : ℂ) : x ∈ S ↔ x ∈ centersAt k := Set.ext_iff.mp hs x
  have hne : (fiber α β m w a).ncard ≠ 1 := by
    rw [h.same_count hK (subset_closure ha) ht,Ne,fiber_one_iff]
    exact hb'
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ :=
    balance_alternative (h.exact_sum hk S hs) ⟨a,(hm a).mpr hp,hne⟩
  have h1 := h.defect_primitive hk hprev ((hm u).mp hu) (by omega)
  have h2 := h.defect_primitive hk hprev ((hm v).mp hv) (by omega)
  obtain ⟨A,hA,hua,_⟩ := h1.2
  obtain ⟨B,hB,hvb,_⟩ := h2.2
  have := (h.finite_fiber hB (subset_closure hvb)).to_subtype
  refine ⟨k,hk,Nat.find_min' hex (show Bad n from ⟨D,hD,d,hd,hb⟩),⟨u,h1,?_⟩,
    v,h2,Set.one_lt_ncard_iff_nontrivial.mp hv'⟩
  exact Set.not_nonempty_iff_eq_empty.mp fun he => (Nat.ne_of_gt
    ((Set.ncard_pos (h.finite_fiber hA (subset_closure hua))).mpr he)) hu'

theorem Seed.injection_criterion (h : Seed α β m w J) :
    (∀ n D, IsComponent n D → ∀ d ∈ closure D, ∃! c, StraightensTo α β m w c d) ↔
    (∀ n d, primitiveAt n d → (fiber α β m w d).Subsingleton) := by
  refine ⟨?_,?_⟩
  · rintro ht n d ⟨_,D,hD,hd,_⟩ _ hu _ hv
    exact (ht n D hD d (subset_closure hd)).unique hu hv
  intro hi n D hD d hd
  by_contra hb
  obtain ⟨k,_,_,_,a,ha,hf⟩ := h.primitive_defect hD hd hb
  exact hf.not_subsingleton (hi k a ha)

end LeanLibrary.Tuning
