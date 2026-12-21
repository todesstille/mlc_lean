module

public import LeanLibrary.ComplexDynamics.SourceMotion.Range

/-! Compatibility of repeated pullbacks along the forward marked half-strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SourceMotion

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- A seed on a forward invariant set of regular points. -/
structure Seed (f : ℂ → ℂ) (S : Set ℂ) (y : ℂ) (G : ℕ → ℂ → ℂ)
    (L : Set ℂ) (F : ℕ → ℂ → ℂ) : Prop where
  subset : L ⊆ S
  marked : y ∈ L
  forward : MapsTo f L L
  regular : ∀ z ∈ L, deriv f z ≠ 0
  changes : ∀ z ∈ L, Moves F id z
  fixes : ∀ᶠ n in atTop, F n y = y
  abel : ∀ K ⊆ L, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K, G n (F n z) = F n (f z)

def step (f : ℂ → ℂ) (M F : ℕ → ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0 => F
  | i+1 => pull f M (step f M F i)

variable {L : Set ℂ} (b : Family f S y G M T) (d : Seed f S y G L F)

include b in
theorem agree_on (hk : IsCompact K) (hi : K ⊆ S) (hd : ∀ z ∈ K, deriv f z ≠ 0)
    {A B : ℕ → ℂ → ℂ} (ha : ∀ z ∈ K, Moves A id z) (hb : ∀ z ∈ K, Moves B id z) :
    ∀ᶠ n in atTop, ∀ z ∈ K, G n (A n z) = G n (B n z) → A n z = B n z := by
  apply compact hk (P := fun n z => G n (A n z) = G n (B n z) → A n z = B n z)
  intro x hx
  exact same_regular b (hi hx) (hd _ hx) index_limit (ha _ hx).limit (hb _ hx).limit

include b d in
theorem steady (i : ℕ) :
    (∀ z ∈ L, Moves (step f M F i) id z) ∧
    ∀ K ⊆ L, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K, step f M F i n z = F n z := by
  induction i with
  | zero => exact ⟨d.changes,fun _ _ _ => Eventually.of_forall (fun _ _ _ => rfl)⟩
  | succ i ih =>
    have hc : ∀ᶠ n in atTop, step f M F i n y = y := by
      filter_upwards [ih.2 {y} (singleton_subset_iff.mpr d.marked) isCompact_singleton,d.fixes]
        with n hn he using (hn y rfl).trans he
    have hm (z : ℂ) (hz : z ∈ L) :=
      b.lift (d.subset hz) (ih.1 _ (d.forward hz)) hc
    refine ⟨fun z hz => (hm z hz).1,?_⟩
    intro K hi hk
    have hK := hk.image_of_continuousOn (b.analytic.continuousOn.mono (hi.trans d.subset))
    have h₁ := ih.2 _ (image_subset_iff.mpr (d.forward.mono_left hi)) hK
    have h₂ := compact hk (P := fun n z => G n (step f M F (i+1) n z) = step f M F i n (f z))
      (fun z hz => (hm _ (hi hz)).2.mono fun _ h => h.2)
    have h₃ := agree_on b hk (hi.trans d.subset) (fun _ hz => d.regular _ (hi hz))
      (A := step f M F (i+1)) (B := F)
      (fun z hz => (hm _ (hi hz)).1) (fun z hz => d.changes _ (hi hz))
    filter_upwards [h₁,h₂,h₃,d.abel K hi hk] with n he ht hh hf z hz
    exact hh z hz (by rw [ht _ hz,he _ (mem_image_of_mem f hz),hf z hz])

include b d in
theorem fixes (i : ℕ) : ∀ᶠ n in atTop, step f M F i n y = y := by
  filter_upwards [(steady b d i).2 {y} (singleton_subset_iff.mpr d.marked) isCompact_singleton,d.fixes]
    with n hn he using (hn y rfl).trans he

end LeanLibrary.SourceMotion
