module

public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Convex.SimplyConnected
public import Mathlib.Analysis.Complex.RemovableSingularity
public import LeanLibrary.ComplexDynamics.Golusin.Sign

/-! Goluzin's sharp logarithmic two-point inequality on a disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

/-- The diagonal is filled by the nonzero derivative. -/
theorem slope_ne (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hw : w ∈ ball (0 : ℂ) R) (hz : z ∈ ball (0 : ℂ) R) : dslope f w z ≠ 0 := by
  by_cases he : z = w
  · rw [he, dslope_same]
    exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf w hw)).mp
      ⟨_, isOpen_ball.mem_nhds hw, hi⟩
  rw [dslope_of_ne f he, slope_def_field]
  exact div_ne_zero (sub_ne_zero.mpr (hi.ne hz hw he)) (sub_ne_zero.mpr he)

/-- A single logarithm handles both evaluation points, with no independent
choice of branch at either endpoint. -/
theorem ratio_log (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hw : ‖w‖ < R) : ∃ g, AnalyticOnNhd ℂ g (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, exp (g z) = dslope f 0 z / dslope f w z := by
  have hw' := mem_ball_zero_iff.mpr hw
  have ho : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self ((norm_nonneg w).trans_lt hw)
  have hd := fun (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) =>
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).mpr hf.differentiableOn
  obtain ⟨g, hg, he⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    ((convex_ball (0:ℂ) R).isSimplyConnected ⟨0,ho⟩) isOpen_ball
    ((hd 0 ho).div (hd w hw') (fun _ hz => slope_ne hf hi hw' hz))
    (by
      rintro ⟨z,hz,he⟩
      exact div_ne_zero (slope_ne hf hi ho hz) (slope_ne hf hi hw' hz) he)
  exact ⟨g, hg.analyticOnNhd isOpen_ball, fun _ hz => he hz⟩

theorem boundary_exp (hi : InjOn f (ball 0 R))
    (hw : ‖w‖ < r) (hr : r < R)
    (hg : ∀ z ∈ ball (0 : ℂ) R, exp (g z) = dslope f 0 z / dslope f w z) (t : ℝ) :
    exp (boundary r w g t) = (f (circleMap 0 r t) - f 0) / (f (circleMap 0 r t) - f w) := by
  have hr0 := (norm_nonneg w).trans_lt hw
  have hz := closedBall_subset_ball hr (circleMap_mem_closedBall (0 : ℂ) hr0.le t)
  have hz0 : circleMap 0 r t ≠ 0 := circleMap_ne_center hr0.ne'
  have hn := circle_avoids hw t
  have hfn := sub_ne_zero.mpr (hi.ne hz (mem_ball_zero_iff.mpr (hw.trans hr)) (sub_ne_zero.mp hn))
  rw [boundary, exp_sub, reflect_exp hw, traceOn, hg _ hz, dslope_of_ne _ hz0,
    dslope_of_ne _ (sub_ne_zero.mp hn), slope_def_field, slope_def_field, sub_zero,
    show 1 - w / circleMap 0 r t = (circleMap 0 r t - w) / circleMap 0 r t by
      rw [sub_div, div_self hz0]]
  field_simp

theorem boundary_inj (hi : InjOn f (ball 0 R))
    (hw : ‖w‖ < r) (hr : r < R) (hn : w ≠ 0)
    (hg : ∀ z ∈ ball (0 : ℂ) R, exp (g z) = dslope f 0 z / dslope f w z) :
    InjOn (boundary r w g) (Ico 0 (2 * Real.pi)) := by
  have hr0 := (norm_nonneg w).trans_lt hw
  have hm := fun t => closedBall_subset_ball hr (circleMap_mem_closedBall (0 : ℂ) hr0.le t)
  have hm' := mem_ball_zero_iff.mpr (hw.trans hr)
  have he := fun t => sub_ne_zero.mpr (hi.ne (hm t) hm' (sub_ne_zero.mp (circle_avoids hw t)))
  intro s hs t ht heq
  have h := congrArg exp heq
  rw [boundary_exp hi hw hr hg, boundary_exp hi hw hr hg, div_eq_div_iff (he s) (he t)] at h
  apply injOn_circleMap_of_abs_sub_le' hr0.ne' (by linarith) hs ht
  apply hi (hm s) (hm t)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (f (circleMap 0 r s) - f (circleMap 0 r t)) * (f 0 - f w) = 0 by
    linear_combination h)).resolve_right
  exact sub_ne_zero.mpr (hi.ne (mem_ball_self (hr0.trans hr)) hm' hn.symm)

/-- The projectively invariant two-point derivative, in squared form. -/
def quotient (f : ℂ → ℂ) (z w : ℂ) :=
  deriv f z * deriv f w * (w - z)^2 / (f w - f z)^2

/-- Sharp logarithmic two-point inequality, with the first point at the center
of a disk of arbitrary radius. -/
theorem center (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hi : InjOn f (ball 0 R))
    (hw : ‖w‖ < R) (hn : w ≠ 0) :
    ∃ L : ℂ, exp L = quotient f 0 w ∧ ‖L‖ ≤ cost w R := by
  obtain ⟨g,ha,hg⟩ := ratio_log hf hi hw
  refine ⟨g 0 - g w, ?_, disk_bound hw hn ha (fun _ hr => boundary_inj hi hr.1 hr.2 hn hg)⟩
  have hw' := mem_ball_zero_iff.mpr hw
  have ho : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self ((norm_nonneg w).trans_lt hw)
  have he := sub_ne_zero.mpr (hi.ne hw' ho hn)
  have hd : deriv f w ≠ 0 := by simpa only [dslope_same] using slope_ne hf hi hw' hw'
  rw [exp_sub, hg _ ho, hg _ hw', dslope_same, dslope_same, dslope_of_ne _ hn.symm,
    dslope_of_ne _ hn, slope_def_field, slope_def_field, quotient, sub_zero, zero_sub,
    ← neg_sub (f w)]
  field_simp

end LeanLibrary.Golusin
