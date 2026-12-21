module

public import LeanLibrary.ComplexDynamics.ZeroRayTurns.Scale

/-! ZeroRayTurns — Data. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ZeroRayTurns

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

structure Data (a : ℂ) (G : ℂ → ℂ) (σ b C t : ℝ) : Prop where
  win : Window a σ radius b C t
  fine : 17*σ ≤ 1
  mem : param a ∈ mandelbrotSet
  series : ExternalSeries (param a) G

theorem point (h : Data a G σ b C t) (hx : 0 ≤ X) : Point radius (ray G X) := by
  have hp := scale_pos X
  have hf := zero_ray_fourth h.mem h.win.shape.up h.series _ hp
  exact ⟨hf.1.le,hf.2,(size h.series norm_one hp).2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (scale_le hx)) (by norm_num))⟩

theorem sample (h : Data a G σ b C t) (hx : 0 ≤ X) :
    Chain a radius (fun n => ray G (X+n)) := by
  refine ⟨fun n => point h (by positivity),?_⟩
  intro i
  rw [Nat.cast_add,Nat.cast_one,← add_assoc,ray,ray,shift]
  exact half_step h.series (scale_pos _)

theorem initial (h : Data a G σ b C t) (hx : 0 ≤ X) (hl : X ≤ 1) :
    ‖1-disk a (ray G X)‖ ≤ σ := by
  have g := h.win.shape
  have hp := scale_pos X
  have hh : 4 ≤ ‖ray G X‖ := by
    unfold ray
    linarith [(size h.series norm_one hp).1,Real.add_one_le_exp (scale X),scale_ge hl]
  have hi := norm_sub_norm_le (ray G X) (conj a)
  rw [norm_conj] at hi
  have hu := difference g (point h hx).im
  nlinarith [g.norms.1,g.pos,norm_nonneg (1-disk a (ray G X))]

theorem initial_depth (h : Data a G σ b C t) (hx : 0 ≤ X) (hl : X ≤ 1) :
    depth a (ray G X) ≤ 1*σ := by
  have hd := norm_sub_norm_le 1 (disk a (ray G X))
  rw [norm_one] at hd
  rw [depth,one_mul]
  exact hd.trans (initial h hx hl)

theorem net (h : Data a G σ b C t) (hv : 1/2 ≤ ‖v‖) (hu : ‖v‖ ≤ 1) :
    ∃ n : ℕ, ‖disk a (ray G n)-v‖ ≤ cost radius C t 1 * σ := by
  have hd := density (K := 1) h.win (sample h le_rfl) h.fine
    (by simpa using initial_depth h (X := 0) le_rfl zero_le_one) hv hu
  simpa only [zero_add] using hd

end LeanLibrary.ZeroRayTurns
