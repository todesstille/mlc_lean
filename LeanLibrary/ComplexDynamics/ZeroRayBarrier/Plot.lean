module

public import LeanLibrary.ComplexDynamics.SlowExternalArc.Result

/-! Part I §4. A horizontal strip crossing by the zero ray prevents deep excursions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ZeroRayBarrier

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

def plot (z : ℂ) : ℂ := z.im + (1-Real.exp z.re)*I

theorem plot_re (z : ℂ) : (plot z).re = z.im := by simp [plot]
theorem plot_im (z : ℂ) : (plot z).im = 1 - ‖exp z‖ := by rw [norm_exp]; simp [plot,-ofReal_exp]

theorem plot_inj : Injective plot := by
  intro z w he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [plot_re,plot_re] at hr
  rw [plot_im,plot_im,norm_exp,norm_exp] at hi
  exact Complex.ext (Real.exp_injective (by linarith)) hr

theorem position (x y : ℝ) :
    ∃ k : ℤ, y < x + k*(2*Real.pi) ∧ x+k*(2*Real.pi) < y+8 := by
  have hp := Real.two_pi_pos
  let k := ⌊(y-x)/(2*Real.pi)⌋
  have hh : (k:ℝ) ≤ (y-x)/(2*Real.pi) := Int.floor_le _
  have hf : (y-x)/(2*Real.pi) < k+1 := Int.lt_floor_add_one _
  refine ⟨k+1,?_⟩
  push_cast
  constructor <;> linarith [(le_div_iff₀ hp).mp hh,(div_lt_iff₀ hp).mp hf,Real.pi_lt_four]

theorem meet (ha : Continuous A) (hb : Continuous B) (hh : X ≤ Y) (hv : x ≤ y)
    (h₁ : 2*W+8 ≤ (A Y).im - (A X).im)
    (hw : ∀ s ∈ Icc x y, |(B s).im-(B x).im| ≤ W)
    (h₂ : ∀ s ∈ Icc X Y,
      1-‖exp (B y)‖ < 1-‖exp (A s)‖ ∧ 1-‖exp (A s)‖ < 1-‖exp (B x)‖) :
    ∃ s ∈ Icc X Y, ∃ l ∈ Icc x y, exp (A s) = exp (B l) := by
  obtain ⟨k,hk,hk'⟩ := position (B x).im ((A X).im+W)
  let F (l : ℝ) := B l + k*(2*Real.pi*I)
  have he (l) : exp (F l) = exp (B l) := by
    unfold F
    rw [exp_add,exp_int_mul_two_pi_mul_I,mul_one]
  have hc : Continuous plot := by unfold plot; fun_prop
  have hf : Continuous F := hb.add continuous_const
  have ht (s) (hs : s ∈ Icc x y) :
      (plot (A X)).re < (plot (F s)).re ∧ (plot (F s)).re < (plot (A Y)).re := by
    have hu := abs_le.mp (hw s hs)
    simp only [plot_re,F,add_im,mul_im,mul_re,I_re,I_im,intCast_re,intCast_im,
      ofReal_re,ofReal_im,re_ofNat,im_ofNat]
    constructor <;> linarith [hu.1,hu.2]
  have hs (s) (hs : s ∈ Icc X Y) :
      (plot (F y)).im < (plot (A s)).im ∧ (plot (A s)).im < (plot (F x)).im := by
    rw [plot_im,plot_im,plot_im,he,he];exact h₂ s hs
  obtain ⟨s,hu,l,hl,hi⟩ := CrossingIntervals.crossing hh hv
    (hc.comp ha).continuousOn (hc.comp hf).continuousOn ht hs
  exact ⟨s,hu,l,hl,(congrArg exp (plot_inj hi)).trans (he l)⟩

end LeanLibrary.ZeroRayBarrier
