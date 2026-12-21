module

public import LeanLibrary.ComplexDynamics.SlowExternalDisk.Input

/-! SlowExternalDisk — Omitted. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlowExternalDisk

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

theorem disk_inj (h : Shape a σ) (hz : z-conj a ≠ 0) (hw : w-conj a ≠ 0)
    (he : disk a z = disk a w) : z=w := by
  have ha := norm_pos_iff.mp (show 0 < ‖a-conj a‖ by
    rw [QuadrantDisks.separation h]; linarith [h.pos])
  apply mul_right_cancel₀ ha
  have hi := (div_eq_div_iff hz hw).mp he
  linear_combination hi

theorem fourth (f : Disk P z r) (ha : w ∉ P '' ball z r) :
    r * ‖deriv P z‖ ≤ 4*‖w-P z‖ := by
  by_contra! hh
  exact ha (LeanLibrary.MovingMark.disk_cover ⟨f.pos,f.analytic,f.injective⟩ (by linarith))

theorem local_chart (h : Shape a σ) (f : Disk P z r) (ha : a ∉ P '' ball z r)
    (hi : (P z).im < 0) :
    Disk (disk a ∘ P) z (r/32) ∧ ∀ w ∈ ball z (r/32), P w - conj a ≠ 0 := by
  have hr := f.pos
  have h₀ : a ≠ P z := fun e => ha ⟨z,mem_ball_self hr,e.symm⟩
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr h₀)
  have h₂ : ‖a-P z‖ < ‖P z-conj a‖ := by
    have := unit h hi
    rw [disk,norm_div,div_lt_one (h.pos.trans_le (sep h hi))] at this
    rw [norm_sub_rev];exact this
  have hn : ∀ w ∈ ball z (r/32), P w - conj a ≠ 0 := by
    intro w hw he
    have hl := mem_ball.mp hw
    have hb := (f.radial (show dist w z ≤ r/2 by linarith)).2
    rw [sub_eq_zero.mp he,dist_comm,dist_eq_norm] at hb
    linarith [mul_lt_mul_of_pos_left hl f.center,fourth f ha]
  have hs : ball z (r/32) ⊆ ball z r := ball_subset_ball (by linarith)
  refine ⟨⟨by positivity,?_,?_⟩,hn⟩
  · intro w hw
    have hp := f.analytic w (hs hw)
    exact (hp.sub analyticAt_const).fun_div (hp.sub analyticAt_const) (hn w hw)
  intro w hw v hv he
  exact f.injective (hs hw) (hs hv) (disk_inj h (hn w hw) (hn v hv) he)

theorem no_fixed (h : Data a G σ b C t) (hz : z ∈ puncturedBall) :
    externalPoint G z ≠ a := by
  intro he
  have hf : quadraticMap (param a) a = a := by unfold quadraticMap param; ring
  have hc := boettcher_equation h.series hz
  rw [he,hf,← he] at hc
  have hm := external_injective h.mem h.series hz (punctured_square hz) hc
  have hn : z ≠ 0 := hz.2
  have hd : (1:ℂ)=z := mul_left_cancel₀ hn (by rw [mul_one,← pow_two]; exact hm)
  have ht : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  rw [← hd,norm_one] at ht
  exact ht.false

end LeanLibrary.SlowExternalDisk
