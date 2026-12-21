module

public import LeanLibrary.ComplexDynamics.Surgery.Charts

/-! A smooth disk model with a prescribed boundary germ and a contracting power law near zero. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

/-- The angular derivative of w^d exp(q(w)) is Re (d + w q'(w)). -/
structure Collar (X : Exterior A) (Y : Exterior B) (f : ℂ → ℂ) (d : ℕ) (q : ℂ → ℂ)
    (t : ℝ) : Prop where
  positive : 0 < t
  below : t < 1
  analytic : AnalyticOnNhd ℂ q (outerBand t)
  angular : ∀ z ∈ outerBand t, 0 < ((d:ℂ) + z * deriv q z).re
  maps : ∀ z ∈ outerBand t, ‖z^d * Complex.exp (q z)‖ < 1
  equation : ∀ z ∈ outerBand t, f (X.point z) = Y.point (z^d * Complex.exp (q z))

structure Model (X : Exterior A) (Y : Exterior B) (f : ℂ → ℂ) (d : ℕ)
    (t s : ℝ) (G : ℂ → ℂ) (c : ℂ) : Prop where
  positive : 0 < t
  lt : t < s
  below : s < 1
  nonzero : c ≠ 0
  maps : MapsTo G puncturedBall puncturedBall
  smooth : ∀ z ∈ puncturedBall, ContDiffAt ℝ 1 G z
  jacobian : ∀ z ∈ puncturedBall, 0 < (fderiv ℝ G z).det
  agrees : ∀ z ∈ outerBand s, f (X.point z) = Y.point (G z)
  power : ∀ z : ℂ, ‖z‖ < t → G z = z^d * c
  contraction : ∀ z ∈ puncturedBall, ‖z‖ < t → ‖X.coord (Y.point (G z))‖ ≤ (1/2:ℝ) * ‖z‖

theorem power_det {c : ℂ} (hd : 0 < d) (hc : c ≠ 0) (hz : z ≠ 0) :
    0 < (fderiv ℝ (fun w : ℂ => w^d * c) z).det := by
  have he := ((hasDerivAt_id' z).fun_pow d).mul_const c
  apply analytic_det he.differentiableAt
  rw [he.deriv]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
    (pow_ne_zero _ hz)) one_ne_zero) hc

theorem Collar.model (h : Collar X Y f d q t) (hd : 0 < d) :
    ∃ (s : ℝ) (G : ℂ → ℂ) (c : ℂ), Model X Y f d t s G c := by
  obtain ⟨r,htr,hr⟩ := exists_between h.below
  obtain ⟨s,hrs,hs⟩ := exists_between hr
  have hr' := h.positive.trans htr
  obtain ⟨σ,hσ⟩ := cutoff_exists hr' hrs
  let K := closedBall (0:ℂ) s \ ball 0 r
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hsub : K ⊆ outerBand t := by
    intro w hw
    exact ⟨htr.trans_le (le_of_not_gt (mt mem_ball_zero_iff.mpr hw.2)),
      (mem_closedBall_zero_iff.mp hw.1).trans_lt hs⟩
  have hn (w) (hw : w ∈ K) : w ≠ 0 := norm_pos_iff.mp (h.positive.trans (hsub hw).1)
  obtain ⟨M₀,hM⟩ := blend_positive hσ hd hK hn (h.analytic.mono hsub)
    (fun z hz => h.angular _ (hsub hz))
  obtain ⟨M,hM₀,hm,hc⟩ := ((eventually_ge_atTop M₀).and
    ((eventually_ge_atTop 0).and (scale_bound X Y hd))).exists
  let G := blend d q σ M
  let c := Complex.exp (-(M:ℂ))
  have hc' : c ≠ 0 := Complex.exp_ne_zero _
  have small (z : ℂ) (hz : ‖z‖ < r) : G =ᶠ[𝓝 z] fun w => w^d * c :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono
      fun _ hw => blend_small hσ hw.le M
  have large (z : ℂ) (hz : s < ‖z‖) : G =ᶠ[𝓝 z] fun w => w^d * Complex.exp (q w) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hz)).mono
      fun _ hw => blend_large hσ (hr'.trans hrs).le hw.le M
  refine ⟨s,G,c,h.positive,htr.trans hrs,hs,hc',?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    refine ⟨mem_ball_zero_iff.mpr ?_,mul_ne_zero (pow_ne_zero _ (disk_ne hw)) (Complex.exp_ne_zero _)⟩
    by_cases hw' : ‖w‖ < r
    · rw [(small _ hw').eq_of_nhds,norm_mul,norm_pow]
      have hle : ‖c‖ ≤ 1 := by
        rw [show c = Complex.exp (-(M:ℂ)) from rfl,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm)
      exact (mul_le_of_le_one_right (by positivity) hle).trans_lt
        (pow_lt_one₀ (norm_nonneg _) (disk_lt hw) hd.ne')
    exact blend_lt hσ hm (disk_lt hw) hd (h.maps _ ⟨htr.trans_le (le_of_not_gt hw'),disk_lt hw⟩)
  · intro w hw
    by_cases hw' : ‖w‖ < r
    · exact (show ContDiffAt ℝ 1 (fun w : ℂ => w^d * c) w by fun_prop).congr_of_eventuallyEq
        (small _ hw')
    exact blend_smooth (h.analytic _ ⟨htr.trans_le (le_of_not_gt hw'),disk_lt hw⟩) hσ.smooth _ _
  · intro w hw
    by_cases hw' : ‖w‖ < r
    · rw [(small _ hw').fderiv_eq]
      exact power_det hd hc' (disk_ne hw)
    by_cases hw'' : s < ‖w‖
    · have hq := h.analytic w ⟨(htr.trans hrs).trans hw'',disk_lt hw⟩
      have hA := (hq.differentiableAt)
      have hd' := ((hasDerivAt_id' w).fun_pow d).fun_mul hA.hasDerivAt.cexp
      rw [(large _ hw'').fderiv_eq]
      refine analytic_det hd'.differentiableAt ?_
      rw [hd'.deriv]
      have hne : (d:ℂ) + w * deriv q w ≠ 0 := fun h' =>
        (h.angular w ⟨(htr.trans hrs).trans hw'',disk_lt hw⟩).ne' (by simp [h'])
      convert mul_ne_zero (mul_ne_zero (pow_ne_zero (d-1) (disk_ne hw)) (Complex.exp_ne_zero (q w))) hne using 1
      obtain _|d := d
      · omega
      rw [Nat.succ_sub_one,pow_succ]
      ring
    exact hM M hM₀ w ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt hw''),mt mem_ball_zero_iff.mp hw'⟩
  · intro w hw
    rw [(large _ hw.1).eq_of_nhds]
    exact h.equation _ ⟨(htr.trans hrs).trans hw.1,hw.2⟩
  · exact fun w hw => (small _ (hw.trans htr)).eq_of_nhds
  · intro w hw hw'
    rw [(small _ (hw'.trans htr)).eq_of_nhds]
    exact hc w hw

end LeanLibrary.Surgery
