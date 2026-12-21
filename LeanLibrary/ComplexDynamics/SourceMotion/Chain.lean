module

public import LeanLibrary.ComplexDynamics.SourceMotion.Seed

/-! Finite compact sets of trajectories, with a common return time. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SourceMotion

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

variable {L : Set ℂ} {i : ℕ}

structure Valid (f : ℂ → ℂ) (S L K : Set ℂ) (i : ℕ) : Prop where
  compact : IsCompact K
  path : ∀ z ∈ K, ∀ k ≤ i, f^[k] z ∈ S
  terminal : MapsTo (f^[i]) K L

theorem Valid.subset (h : Valid f S L K i) : K ⊆ S := fun _ hz => h.path _ hz 0 (Nat.zero_le _)

variable (b : Family f S y G M T) (d : Seed f S y G L F)

include b in
theorem advance (h : Valid f S L K (i+1)) : Valid f S L (f '' K) i := by
  refine ⟨h.compact.image_of_continuousOn (b.analytic.continuousOn.mono h.subset),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ k hk
    exact h.path _ hz (k+1) (by omega)
  rintro _ ⟨z,hz,rfl⟩
  exact h.terminal hz

include b d in
theorem shifts (h : Valid f S L K i) : Valid f S L (f '' K) i := by
  apply advance b
  refine ⟨h.compact,?_,fun z hz => ?_⟩
  · intro z hz k hk
    rcases Nat.eq_or_lt_of_le hk with rfl|hl
    · rw [iterate_succ_apply']
      exact d.subset (d.forward (h.terminal hz))
    exact h.path z hz _ (by omega)
  rw [iterate_succ_apply']
  exact d.forward (h.terminal hz)

include b d in
theorem repeat_compatible (h : Valid f S L K i) :
    ∀ᶠ n in atTop, ∀ z ∈ K, step f M F (i+1) n z = step f M F i n z := by
  induction i generalizing K with
  | zero => exact (steady b d 1).2 K h.terminal h.compact
  | succ i ih =>
    filter_upwards [ih (advance b h)] with n hn z hz
    exact pull_same (f := f) (M := M) (F := step f M F (i+1)) (G := step f M F i) n
      (hn _ (mem_image_of_mem f hz))

include b d in
theorem movement (h : Valid f S L K i) : ∀ z ∈ K, Moves (step f M F i) id z := by
  induction i generalizing K with
  | zero => exact fun _ hz => d.changes _ (h.terminal hz)
  | succ i ih =>
    intro z hz
    exact (b.lift (h.subset hz) (ih (advance b h) _ (mem_image_of_mem f hz)) (fixes b d i)).1

include b d in
theorem forward_eq (h : Valid f S L K i) :
    ∀ᶠ n in atTop, ∀ z ∈ K, step f M F i n z ∈ T n ∧
      G n (step f M F i n z) = step f M F i n (f z) := by
  have ha := movement b d (shifts b d h)
  obtain ⟨_,he⟩ := b.compact_lift h.compact h.subset
    (fun z hz => ha _ (mem_image_of_mem f hz)) (fixes b d i)
  filter_upwards [repeat_compatible b d h,he] with n hn ht z hz
  rw [← hn _ hz]
  exact ht.2 z hz

end LeanLibrary.SourceMotion
