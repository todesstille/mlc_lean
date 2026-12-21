module

public import LeanLibrary.ComplexDynamics.BackwardProgress.Result

/-! Part I §4. Discrete backward turns, chord and density estimates. -/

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

structure Chain (a : ℂ) (R : ℝ) (Z : ℕ → ℂ) : Prop where
  mem : ∀ i, Point R (Z i)
  next : ∀ i, step a (Z (i+1)) = Z i

theorem Chain.tail (p : Chain a R Z) (n : ℕ) : Chain a R (fun j => Z (n+j)) :=
  ⟨fun _ => p.mem _, fun _ => p.next _⟩

theorem Chain.prefix (p : Chain a R Z) (m : ℕ) : Back a R Z m :=
  ⟨fun i _ => p.mem i,fun i _ => p.next i⟩

theorem Chain.motion (p : Chain a R Z) (g : Window a σ R b C t) (m : ℕ) :
    0 ≤ depth a (Z m)-depth a (Z 0) ∧
    depth a (Z m)-depth a (Z 0) ≤ (144*(R+1)+2*C)*σ*(1+m*σ) := by
  have hh : Segment a R (fun i => Z (m-i)) m := by
    refine ⟨fun i _ => p.mem _,?_⟩
    intro i hi
    rw [show m-i = m-(i+1)+1 by omega,p.next]
  simpa only [Nat.sub_zero,Nat.sub_self] using sum_drift g.shape hh g.high

def unitVec (x : ℝ) := Complex.exp (x * I)

theorem len (x : ℝ) : ‖unitVec x‖ = 1 := norm_exp_ofReal_mul_I _

theorem periodic (x : ℝ) : unitVec (x+2*Real.pi) = unitVec x := by
  simp only [unitVec,ofReal_add,ofReal_mul,ofReal_ofNat,add_mul,exp_periodic _]

theorem back_arg (hf : 1 ≤ ‖f‖) (hu : u=v*f) (hx : u=‖u‖*unitVec x) :
    v = ‖v‖*unitVec (x-arg f) := by
  have hn := norm_pos_iff.mp (show 0 < ‖f‖ by linarith)
  apply mul_right_cancel₀ hn
  conv_rhs => rhs; rw [← norm_mul_exp_arg_mul_I f]
  rw [← hu,hx]
  rw [hu,norm_mul,ofReal_mul]
  unfold unitVec
  rw [ofReal_sub,sub_mul,exp_sub]
  field_simp

theorem chord (hu : u=‖u‖*unitVec x) (hv : v=‖v‖*unitVec y)
    (hx : |x-y| ≤ 1) (hm : ‖u‖ ≤ ‖v‖) (hn : ‖u‖ ≤ 1) :
    ‖u-v‖ ≤ ‖v‖-‖u‖+2*|x-y| := by
  have hd : ‖unitVec x-unitVec y‖ ≤ 2*|x-y| := by
    rw [show unitVec x-unitVec y = unitVec y*(unitVec (x-y)-1) by
      unfold unitVec; rw [ofReal_sub,sub_mul,exp_sub]; field_simp]
    rw [norm_mul,len,one_mul]
    have he : ‖((x-y:ℝ):ℂ)*I‖ = |x-y| := by
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact (norm_exp_sub_one_le (he.trans_le hx)).trans (by rw [he])
  have he : u-v = ((‖u‖:ℂ)-‖v‖)*unitVec y + ‖u‖*(unitVec x-unitVec y) := by
    calc
      _ = ‖u‖*unitVec x-‖v‖*unitVec y := congrArg₂ (· - ·) hu hv
      _ = _ := by ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,len,mul_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hm),norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  linarith [mul_le_mul_of_nonneg_right hn (norm_nonneg (unitVec x-unitVec y))]

end LeanLibrary.BackwardTurns
