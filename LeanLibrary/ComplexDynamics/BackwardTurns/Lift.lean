module

public import LeanLibrary.ComplexDynamics.BackwardTurns.Chain

/-! BackwardTurns — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BackwardTurns

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

def phase (a : ℂ) (Z : ℕ → ℂ) (n : ℕ) :=
  arg (disk a (Z 0)) + ∑ i ∈ Finset.range n, -arg (factor a (Z (i+1)))

theorem start (a : ℂ) (Z : ℕ → ℂ) : phase a Z 0 = arg (disk a (Z 0)) := by
  simp [phase]

theorem next_phase (a : ℂ) (Z : ℕ → ℂ) (n : ℕ) :
    phase a Z (n+1) = phase a Z n - arg (factor a (Z (n+1))) := by
  rw [phase,Finset.sum_range_succ,phase]; ring

theorem lift_phase (g : Window a σ R b C t) (p : Chain a R Z) (n : ℕ) :
    disk a (Z n) = ‖disk a (Z n)‖ * unitVec (phase a Z n) := by
  induction n with
  | zero => rw [start]; exact (norm_mul_exp_arg_mul_I _).symm
  | succ n ih =>
    have hw := p.mem n
    rw [← p.next n] at hw
    have hu := relation g.shape (p.mem _) hw
    rw [p.next n] at hu
    rw [next_phase]
    exact back_arg (control g (p.mem _) hw).one hu ih

theorem advance (g : Window a σ R b C t) (p : Chain a R Z) (n : ℕ) :
    t*σ ≤ phase a Z (n+1)-phase a Z n ∧ phase a Z (n+1)-phase a Z n ≤ 17*σ := by
  have hw := p.mem n
  rw [← p.next n] at hw
  have hf := turn g.shape (p.mem _) hw g.high g.fine
  have hR := g.radius
  have hs := g.shape.pos
  have hi : t*σ ≤ σ/(4*(R+1)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right g.fit hs.le]
  rw [next_phase]
  rw [neg_div] at hf
  constructor <;> linarith [hf.1,hf.2]

theorem hit (g : Window a σ R b C t) (p : Chain a R Z)
    (hy : phase a Z 0 < y) (hk : y ≤ phase a Z 0+K) :
    ∃ n : ℕ, y ≤ phase a Z (n+1) ∧ phase a Z n < y ∧
      phase a Z (n+1) ≤ y+17*σ ∧ (n+1:ℕ)*σ ≤ K/t+1 := by
  have hs := g.shape.pos
  have ht := g.speed
  have hc : ∀ i : ℕ, phase a Z 0 + i*(t*σ) ≤ phase a Z i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => push_cast; linarith [(advance g p i).1]
  obtain ⟨j,hj⟩ := exists_nat_gt (K/(t*σ))
  have he : ∃ i : ℕ, y ≤ phase a Z i :=
    ⟨j,by linarith [(div_lt_iff₀ (mul_pos ht hs)).mp hj,hc j]⟩
  have hl := Nat.find_spec he
  have hm : ∀ i < Nat.find he, ¬y ≤ phase a Z i := fun _ h => Nat.find_min he h
  generalize Nat.find he = m at hl hm
  cases m with
  | zero => linarith
  | succ n =>
    have hh := lt_of_not_ge (hm n (Nat.lt_succ_self n))
    refine ⟨n,hl,hh,by linarith [(advance g p n).2],?_⟩
    have hi : (n:ℝ)*σ ≤ K/t := (le_div_iff₀ ht).mpr (by linarith [hc n])
    push_cast; linarith [g.shape.small]

end LeanLibrary.BackwardTurns
