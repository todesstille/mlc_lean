module

public import LeanLibrary.ComplexDynamics.BackwardProgress.Score

/-! BackwardProgress — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BackwardProgress

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

/-- Backward segments, with index zero at the outer end. -/
structure Back (a : ℂ) (R : ℝ) (Z : ℕ → ℂ) (m : ℕ) : Prop where
  mem : ∀ i ≤ m, Point R (Z i)
  next : ∀ i < m, step a (Z (i+1)) = Z i

variable {Z : ℕ → ℂ}

theorem Back.decreasing (p : Back a R Z m) (g : Window a σ R b C t) :
    AntitoneOn (fun i => ‖disk a (Z i)‖) (Iic m) := by
  intro i hi j hj hij
  change i ≤ m at hi
  change j ≤ m at hj
  change ‖disk a (Z j)‖ ≤ ‖disk a (Z i)‖
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    have hw := p.mem j (by omega)
    rw [← p.next j hj] at hw
    have hh := (drift g.shape (p.mem (j+1) hj) hw g.high).1
    rw [p.next j hj,depth,depth] at hh
    exact le_trans (by linarith : ‖disk a (Z (j+1))‖ ≤ ‖disk a (Z j)‖) (ih (by omega))

theorem total (g : Window a σ R b C t) (p : Back a R Z m) (h : 1/2 ≤ ‖disk a (Z m)‖) :
    m*(t*σ^2/2) ≤ score σ b t (disk a (Z m))-score σ b t (disk a (Z 0)) := by
  let F (i : ℕ) := score σ b t (disk a (Z i))
  have hi : ∀ i ∈ Finset.range m, t*σ^2/2 ≤ F (i+1)-F i := by
    intro i hi
    have hj := Finset.mem_range.mp hi
    have hw := p.mem i hj.le
    have hm : 1/2 ≤ ‖disk a (Z i)‖ := h.trans (p.decreasing g (show i ∈ Iic m from hj.le) (show m ∈ Iic m from mem_Iic.mpr le_rfl) hj.le)
    rw [← p.next i hj] at hw hm
    have hh := increment g (p.mem _ hj) hw hm
    rw [p.next i hj] at hh
    exact hh
  have he := Finset.sum_le_sum hi
  rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  exact he

def time (b t L : ℝ) := (4+4*L*weight b t)/t

theorem penetration (g : Window a σ R b C t) (p : Back a R Z m)
    (hl : L*σ ≤ 1/2) (hm : time b t L < m*σ) :
    Z m ∈ region a σ L := by
  have hu := p.mem m le_rfl
  have hs := g.shape.pos
  refine ⟨hu.im,?_⟩
  by_contra! h
  rw [depth] at h
  have h₁ := lower hs g.pos g.speed (unit g.shape (p.mem 0 (Nat.zero_le _)).im).le
  have h₂ := upper hs g.pos g.speed (unit g.shape hu.im).le h
  have h₃ := total g p (by linarith)
  have h₄ := (div_lt_iff₀ g.speed).mp hm
  linarith [mul_lt_mul_of_pos_right h₄ hs]

end LeanLibrary.BackwardProgress
