module

public import LeanLibrary.ComplexDynamics.EscapePaths.BasinStrip

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

theorem real_post (n : ℕ) : 0 ≤ (Q^[n] (1/4)).re ∧ (Q^[n] (1/4)).im = 0 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [iterate_succ_apply']
    generalize h : Q^[n] (1/4) = z at *
    norm_num [quadraticMap,sq,ih.2]
    nlinarith

theorem tip_free (h : dist u tip < 1/8) : freeDisk (1/4) u (1/4) := by
  intro n hn
  have hh := dist_triangle (Q^[n] (1/4)) u tip
  have hc := (re_le_norm (Q^[n] (1/4) - tip))
  rw [← dist_eq_norm,sub_re] at hc
  norm_num at hc
  linarith [(real_post n).1,mem_ball.mp hn]

theorem back_bound (h : ‖Q^[k] u‖ < 2) : ‖u‖ < 2 := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply] at h
    have hh := ih h
    have ht := norm_sub_le (Q u) (1/4)
    rw [show Q u - 1/4 = u^2 by simp [quadraticMap],norm_pow] at ht
    norm_num at ht
    nlinarith

/-- Uniform small pullbacks at the other preimage of the parabolic
fixed point. Its distance from the entire postcritical orbit is positive. -/
theorem tip_pullback (he : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, ∀ S : Set ℂ, IsPreconnected S →
      (∀ w ∈ S, dist (Q^[n] w) tip < δ) → ∀ x ∈ S, ∀ z ∈ S, dist z x < ε := by
  let R : ℝ := 1/4
  have hr : 0 < R := by norm_num [R]
  refine ⟨min (1/32) (ε/64),by positivity,?_⟩
  intro n S hp hh x hx z hz
  have H (w : ℂ) (hw : w ∈ S) : dist (Q^[n] w) (Q^[n] x) < min (R/2) (ε/32) := by
    refine (dist_triangle_right _ _ tip).trans_lt ?_
    have h := lt_min_iff.mp (hh w hw)
    have h' := lt_min_iff.mp (hh x hx)
    unfold R
    exact lt_min (by linarith) (by linarith)
  have ht : thinImage (1/4) x n R S := fun w hw => (lt_min_iff.mp (H w hw)).1
  have h₀ : dist (Q^[n] x) tip < 1/8 := (lt_min_iff.mp (hh x hx)).1.trans (by norm_num)
  obtain ⟨G,hG⟩ := disk_inverse hr (tip_free h₀)
  obtain ⟨w,hw,rfl⟩ := connected_lift hG hr hp hx ht hz
  have hb : MapsTo G DiskRadical.unitBall (ball 0 2) := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    apply back_bound (k := n)
    have H := (dist_triangle (Q^[n] (G w)) (Q^[n] x) tip).trans_lt
      (add_lt_add (mem_ball.mp (inverse_range hG hr hw)) h₀)
    rw [← dist_zero_right]
    refine (dist_triangle _ tip 0).trans_lt ?_
    rw [dist_zero_right]
    norm_num [R] at H ⊢
    linarith
  have hu := (half_omit hw).1
  have hl := RadialOscillation.local_oscillation hG.analytic.differentiableOn hb zero_lt_one hu
  rw [hG.value,dist_zero_right] at hl
  have hd := (lt_min_iff.mp (H _ hz)).2
  rw [hG.identity _ hu,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos hr] at hd
  unfold R at hd
  linarith

end LeanLibrary.EscapePaths
