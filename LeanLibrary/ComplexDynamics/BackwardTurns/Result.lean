module

public import LeanLibrary.ComplexDynamics.BackwardTurns.Reach

/-! BackwardTurns — Result. -/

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

theorem radius_hit (g : Window a σ R b C t) (p : Chain a R Z)
    (hx : depth a (Z 0) ≤ K*σ) (hv : 1/2 ≤ ‖v‖) (hu : ‖v‖ ≤ 1) :
    ∃ n : ℕ, ‖disk a (Z n)‖ ≤ ‖v‖ ∧
      ‖v‖-‖disk a (Z n)‖ ≤ (K+2*(144*(R+1)+2*C))*σ := by
  have hs := g.shape.pos
  have hC := pos_of_mul_pos_left (g.shape.up.trans_le g.high) (pow_nonneg hs.le _)
  have hR := g.radius
  let L := (1-‖v‖)/σ
  have he : L*σ=1-‖v‖ := div_mul_cancel₀ _ hs.ne'
  obtain ⟨j,hj⟩ := exists_nat_gt (time b t L/σ)
  have hp := penetration g (p.prefix j) (show L*σ ≤ 1/2 by linarith) ((div_lt_iff₀ hs).mp hj)
  have hm := hp.2
  unfold depth at hm hx
  have hq : ∃ n, ‖disk a (Z n)‖ ≤ ‖v‖ := ⟨j,by linarith⟩
  have hl := Nat.find_spec hq
  have hf : ∀ i < Nat.find hq, ¬‖disk a (Z i)‖ ≤ ‖v‖ := fun _ h => Nat.find_min hq h
  refine ⟨Nat.find hq,hl,?_⟩
  generalize Nat.find hq = n at hf ⊢
  cases n with
  | zero =>
    linarith [show 0 ≤ (144*(R+1)+2*C)*σ by positivity]
  | succ n =>
    have hd := ((p.tail n).motion g 1).2
    simp only [depth,Nat.cast_one,one_mul,Nat.add_zero] at hd
    have hu' := hf n (Nat.lt_succ_self _)
    have hk : 0 ≤ K*σ := by linarith [unit g.shape (p.mem 0).im]
    have hi := mul_le_mul_of_nonneg_left (show 1+σ ≤ 2 by linarith [g.shape.small])
      (show 0 ≤ (144*(R+1)+2*C)*σ by positivity)
    linarith

def cost (R C t K : ℝ) := K+2*(144*(R+1)+2*C)+fee R C t

/-- Approximate every point of the closed outer half-annulus by the
integer orbit alone. The bound is uniform up to the unit circle. -/
theorem density (g : Window a σ R b C t) (p : Chain a R Z) (hs : 17*σ ≤ 1)
    (hx : depth a (Z 0) ≤ K*σ) (hv : 1/2 ≤ ‖v‖) (hu : ‖v‖ ≤ 1) :
    ∃ n : ℕ, ‖disk a (Z n)-v‖ ≤ cost R C t K * σ := by
  obtain ⟨n,hn,hl⟩ := radius_hit g p hx hv hu
  let Y := fun j => Z (n+j)
  have he : v = ‖v‖*unitVec (arg v+2*Real.pi) := by
    rw [periodic]; exact (norm_mul_exp_arg_mul_I v).symm
  have hy : phase a Y 0 < arg v+2*Real.pi := by
    rw [start]
    linarith [neg_pi_lt_arg v,arg_le_pi (disk a (Y 0))]
  have hk : arg v+2*Real.pi ≤ phase a Y 0+16 := by
    rw [start]
    linarith [arg_le_pi v,neg_pi_lt_arg (disk a (Y 0)),Real.pi_lt_four]
  obtain ⟨j,_,_,_,_,hh⟩ := reach g (p.tail n) hs he hn hy hk
  change ‖disk a (Z (n+(j+1)))-v‖ ≤ ‖v‖-‖disk a (Z n)‖+fee R C t*σ at hh
  refine ⟨n+(j+1),?_⟩
  unfold cost
  linarith

end LeanLibrary.BackwardTurns
