module

public import LeanLibrary.ComplexDynamics.SlowExternalArc.Derivative

/-! SlowExternalArc — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlowExternalArc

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

def curve (a : ℂ) (G : ℂ → ℂ) (u : ℂ) (x : ℝ) := chart a G (input u x)
def velocity (a : ℂ) (G : ℂ → ℂ) (u : ℂ) (x : ℝ) :=
  (-(Real.exp x:ℂ)*input u x)*deriv (chart a G) (input u x)

structure Arc (a : ℂ) (G : ℂ → ℂ) (u : ℂ) (d : ℕ) (x y : ℝ) : Prop where
  le : x ≤ y
  deg : 1 < d
  unit : ‖u‖=1
  ne : u ≠ 1
  cycle : u^d=u
  height : d*Real.exp y ≤ 1/8
  lower : ∀ s ∈ Icc x y, (dynRay G u (Real.exp s)).im < 0
  half : ∀ s ∈ Icc x y, 1/2 ≤ ‖curve a G u s‖

theorem derivative (h : Data a G σ b C t) (p : Arc a G u d x y) (hs : s ∈ Icc x y) :
    HasDerivAt (curve a G u) (velocity a G u s) s ∧
    ‖velocity a G u s‖ ≤ SlowExternalDisk.speed C t*σ := by
  have hp := Real.exp_pos s
  have hl := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2)
    (Nat.cast_nonneg d)).trans p.height
  have hd := (chart_local h p.deg p.unit p.ne p.cycle hp hl (p.lower _ hs)).1
  have hk := slow h p.deg p.unit p.ne p.cycle hp hl (p.lower _ hs) (p.half _ hs)
  constructor
  · have hf := (hd.analytic _ (mem_ball_self hd.pos)).differentiableAt.hasDerivAt
    exact hf.scomp s (rate u s)
  unfold velocity input
  rw [norm_mul,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_input p.unit]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)))
    (norm_nonneg _)) hk

theorem oscillation (h : Data a G σ b C t) (p : Arc a G u d x y) :
    ∃ B : ℝ → ℂ, Continuous B ∧ (∀ s ∈ Icc x y, exp (B s) = curve a G u s) ∧
      ∀ s ∈ Icc x y, |(B s).im-(B x).im| ≤ 2*(SlowExternalDisk.speed C t*σ)*(y-x) := by
  have h₀ (s) (hs : s ∈ Icc x y) := derivative h p hs
  have hn (s) (hs : s ∈ Icc x y) : 0 < ‖curve a G u s‖ :=
    lt_of_lt_of_le (by norm_num) (p.half _ hs)
  obtain ⟨B,hB,he⟩ := lift_interval p.le
    (fun s hs => (h₀ s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => norm_pos_iff.mp (hn s hs))
  refine ⟨B,hB,he,?_⟩
  let M := SlowExternalDisk.speed C t*σ
  have hx := left_mem_Icc.mpr p.le
  have hm : 0 ≤ M := (norm_nonneg _).trans (h₀ _ hx).2
  have hd (s) (hs : s ∈ Icc x y) :=
    differentiate hB he hs (h₀ s hs).1
  have hu (s) (hs : s ∈ Icc x y) :
      ‖velocity a G u s / curve a G u s‖ ≤ 2*M := by
    rw [norm_div,div_le_iff₀ (hn s hs)]
    exact (h₀ s hs).2.trans (by nlinarith [p.half s hs])
  intro s hs
  have hh := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd hu hx hs
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)] at hh
  rw [← sub_im]
  exact ((abs_im_le_norm _).trans hh).trans (mul_le_mul_of_nonneg_left (by linarith [hs.2])
    (by positivity))

end LeanLibrary.SlowExternalArc
