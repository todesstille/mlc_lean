module

public import LeanLibrary.ComplexDynamics.DilationChain.Patch

/-! DilationChain — Layers. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DilationChain

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

open LeanLibrary.ExternalBand

/-- A compact starting band may touch its first translate but has
no intersection with any higher one. -/
def Spaced (L : ℂ) (S : Set ℂ) :=
  ∀ i : ℕ, 2 ≤ i → ∀ z ∈ S, L^i*z ∉ S

def layers (L : ℂ) (S : Set ℂ) (k : ℕ) :=
  {z | ∃ i ≤ k, ∃ w ∈ S, L^i*w = z}

theorem first (L : ℂ) (S : Set ℂ) : layers L S 0 = S := by
  ext z
  simp [layers]

theorem grow (L : ℂ) (S : Set ℂ) (k : ℕ) :
    layers L S (k+1) = layers L S k ∪ (fun z => L*z) '' layers L S k := by
  ext z
  constructor
  · rintro ⟨i,hi,w,hw,rfl⟩
    cases i with
    | zero => exact Or.inl ⟨0,Nat.zero_le _,w,hw,rfl⟩
    | succ i => exact Or.inr ⟨L^i*w,⟨i,by omega,w,hw,rfl⟩,by rw [pow_succ',mul_assoc]⟩
  rintro (⟨i,hi,w,hw,rfl⟩|⟨_,⟨i,hi,w,hw,rfl⟩,rfl⟩)
  · exact ⟨i,by omega,w,hw,rfl⟩
  exact ⟨i+1,by omega,w,hw,by rw [pow_succ',mul_assoc]⟩

theorem closed (hs : IsClosed S) (hl : L ≠ 0) (k : ℕ) : IsClosed (layers L S k) := by
  induction k with
  | zero => rwa [first]
  | succ k ih =>
    rw [grow]
    exact ih.union ((Homeomorph.mulLeft₀ L hl).isClosedMap _ ih)

theorem compact (hs : IsCompact S) (L : ℂ) (k : ℕ) : IsCompact (layers L S k) := by
  induction k with
  | zero => rwa [first]
  | succ k ih =>
    rw [grow]
    exact ih.union (ih.image (by fun_prop))

/-- The extra end introduces no unaccounted return law. -/
theorem previous {z : ℂ} (h : Spaced L S) (hl : L ≠ 0)
    (hz : z ∈ layers L S (n+1)) (hw : L*z ∈ layers L S (n+1)) :
    z ∈ layers L S n := by
  obtain ⟨i,hi,w,hw',he⟩ := hw
  cases i with
  | zero =>
    rw [pow_zero,one_mul] at he
    subst w
    obtain ⟨i,hi,w,hv,rfl⟩ := hz
    by_cases hn : i ≤ n
    · exact ⟨i,hn,w,hv,rfl⟩
    exact (h (i+1) (by omega) _ hv (by rw [pow_succ',mul_assoc];exact hw')).elim
  | succ i =>
    rw [pow_succ',mul_assoc] at he
    exact ⟨i,by omega,w,hw',mul_left_cancel₀ hl he⟩

end LeanLibrary.DilationChain
