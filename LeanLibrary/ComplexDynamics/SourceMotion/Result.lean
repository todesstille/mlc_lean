module

public import LeanLibrary.ComplexDynamics.SourceMotion.Chain

/-! Simultaneous motion of every level of a finite compact orbit segment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SourceMotion

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

variable {L : Set ℂ} {i : ℕ}

def trace (f : ℂ → ℂ) (K : Set ℂ) (i : ℕ) := ⋃ k ∈ Set.Iic i, f^[k] '' K

theorem included (hz : z ∈ K) {k : ℕ} (hk : k ≤ i) :
    f^[k] z ∈ trace f K i := mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_image_of_mem _ hz⟩⟩

variable (b : Family f S y G M T) (d : Seed f S y G L F)

include b d in
theorem complete (h : Valid f S L K i) : Valid f S L (trace f K i) i := by
  have H (k : ℕ) : Valid f S L (f^[k] '' K) i := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have he : f^[k+1] = f ∘ f^[k] := iterate_succ' f k
      rw [he,image_comp]
      exact shifts b d ih
  refine ⟨(finite_Iic i).isCompact_biUnion (fun k _ => (H k).compact),?_,?_⟩
  · intro z hz
    obtain ⟨k,ht⟩ := mem_iUnion.mp hz
    obtain ⟨_,hk⟩ := mem_iUnion.mp ht
    exact (H k).path _ hk
  intro z hz
  obtain ⟨k,ht⟩ := mem_iUnion.mp hz
  obtain ⟨_,hk⟩ := mem_iUnion.mp ht
  exact (H k).terminal hk

structure Carries (f : ℂ → ℂ) (K : Set ℂ) (i : ℕ) (g : ℂ → ℂ) (V : Set ℂ)
    (A Y : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ A (trace f K i)
  injective : InjOn A (trace f K i)
  maps : MapsTo A (trace f K i) V
  next : ∀ z ∈ trace f K i, g (A z) = A (f z)
  end_eq : ∀ z ∈ K, A (f^[i] z) = Y (f^[i] z)

include b d in
theorem motion (h : Valid f S L K i) :
    (∀ z ∈ trace f K i, Moves (step f M F i) id z) ∧
    ∀ᶠ n in atTop, Carries f K i (G n) (T n) (step f M F i n) (F n) := by
  have ht := complete b d h
  have hm := movement b d ht
  have hn := compact ht.compact (P := fun n z => AnalyticAt ℂ (step f M F i n) z)
    (fun z hz => (hm z hz).regular)
  have hk (k : ℕ) : Valid f S L (f^[k] '' K) i := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [iterate_succ',image_comp]
      exact shifts b d ih
  have he := (steady b d i).2 (f^[i] '' K) (image_subset_iff.mpr h.terminal)
    (hk i).compact
  refine ⟨hm,?_⟩
  filter_upwards [hn,inj_compact ht.compact hm (injOn_id _) (by simp),
    forward_eq b d ht,he] with n ha hi hf hy
  exact ⟨ha,hi,fun _ hz => (hf _ hz).1,fun _ hz => (hf _ hz).2,
    fun z hz => hy _ (mem_image_of_mem _ hz)⟩

variable {A Y : ℂ → ℂ} {V : Set ℂ}

theorem Carries.iterate_eq (p : Carries f K i g V A Y) (hz : z ∈ K) {k : ℕ} (hk : k ≤ i) :
    g^[k] (A z) = A (f^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih (by omega),p.next _ (included hz (by omega : k ≤ i)),iterate_succ_apply']

theorem Carries.contacts (p : Carries f K i g V A Y) (hx : x ∈ K) (hy : y ∈ K) (hi : 1 ≤ i) :
    (A x = A y ↔ x = y) ∧ (g (A x) = A y ↔ f x = y) := by
  have hx' : x ∈ trace f K i := included hx (Nat.zero_le _)
  have hy' : y ∈ trace f K i := included hy (Nat.zero_le _)
  have hh : f x ∈ trace f K i := included hx hi
  rw [p.next _ hx']
  exact ⟨p.injective.eq_iff hx' hy',p.injective.eq_iff hh hy'⟩

theorem Carries.path (p : Carries f K i g V A Y) (hx : x ∈ K)
    (hg : g 0 = 0) (hn : Y (f^[i] x) ≠ 0) :
    LeanLibrary.ParabolicReturn.Travel g V i (A x) (Y (f^[i] x)) := by
  have he := (p.iterate_eq hx (le_refl i)).trans (p.end_eq x hx)
  refine ⟨he,fun k hk => ⟨by rw [p.iterate_eq hx hk]; exact p.maps (included hx hk),?_⟩⟩
  intro hz
  change g^[k] (A x) = 0 at hz
  apply hn
  rw [← he,← Nat.sub_add_cancel hk,iterate_add_apply,hz,iterate_fixed hg]

end LeanLibrary.SourceMotion
