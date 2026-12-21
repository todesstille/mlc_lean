module

public import LeanLibrary.ComplexDynamics.Golusin.Kernel

/-! Determining the sign by moving the inner circle to the pole. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

theorem cost_cont (hw : ‖w‖ < r) : ContinuousAt (cost w) r := by
  have hr := (norm_nonneg w).trans_lt hw
  have h : 0 < 1 - ‖w‖ ^ 2 / r ^ 2 :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by gcongr))
  exact ((continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2)
    (pow_ne_zero 2 hr.ne'))).log h.ne').neg

theorem cost_diverges (hw : w ≠ 0) : Tendsto (cost w) (𝓝[>] ‖w‖) atTop := by
  have hn := norm_pos_iff.mpr hw
  apply tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp (f := fun r => 1 - ‖w‖ ^ 2 / r ^ 2) _)
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hc : ContinuousAt (fun r => 1 - ‖w‖ ^ 2 / r ^ 2) ‖w‖ :=
      continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 hn.ne'))
    simpa [ContinuousWithinAt, div_self (pow_ne_zero 2 hn.ne')] using hc.continuousWithinAt (s := Ioi ‖w‖)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change ‖w‖ < r at hr
    have := hn.trans hr
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by gcongr))

def boundary (r : ℝ) (w : ℂ) (f : ℂ → ℂ) (t : ℝ) :=
  traceOn r f t - conj (traceOn r (kernel r w) t)

theorem area_ne_cost (hw : ‖w‖ < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hi : InjOn (boundary r w f) (Ico 0 (2 * Real.pi))) :
    area (traceOn r f) ≠ 2 * Real.pi * cost w r := by
  have hr := ((norm_nonneg w).trans_lt hw).le
  have hh := trace_loop hr hf
  have hk := trace_loop hr (kernel_analytic hw)
  have h := (hh.sub hk.reflect).area_ne hi
  rwa [hh.area_sub_reflect hk (trace_orthogonal hr hf (kernel_analytic hw)),
    kernel_area hw, sub_ne_zero] at h

/-- For every intermediate circle the same orientation is forced. -/
theorem area_lt_cost (hw : ‖w‖ < R) (hn : w ≠ 0) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hi : ∀ r ∈ Ioc ‖w‖ R, InjOn (boundary r w f) (Ico 0 (2 * Real.pi))) :
    area (traceOn R f) < 2 * Real.pi * cost w R := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (trace_area_continuous hf)
  have ht := (cost_diverges hn).const_mul_atTop Real.two_pi_pos
  obtain ⟨s, ⟨hs,hsR⟩, hB'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hw)).and
    (ht.eventually (eventually_gt_atTop B))).exists
  have hs0 := ((norm_nonneg w).trans_lt hs).le
  have hb : area (traceOn s f) ≤ B := hB ⟨s, ⟨hs0,hsR.le⟩,rfl⟩
  let D (r : ℝ) := area (traceOn r f) - 2 * Real.pi * cost w r
  have hd : ContinuousOn D (Icc s R) :=
    ((trace_area_continuous hf).mono (Icc_subset_Icc_left hs0)).sub
      (continuousOn_const.mul fun _ h => (cost_cont (hs.trans_le h.1)).continuousWithinAt)
  by_contra! h
  obtain ⟨r,⟨hsr,hrR⟩,hr⟩ := intermediate_value_Icc hsR.le hd
    (show (0:ℝ) ∈ Icc (D s) (D R) from ⟨sub_nonpos.mpr (hb.trans hB'.le), sub_nonneg.mpr h⟩)
  exact area_ne_cost (hs.trans_le hsr) (hf.mono (closedBall_subset_closedBall hrR))
    (hi r ⟨hs.trans_le hsr,hrR⟩) (sub_eq_zero.mp hr)

theorem disk_bound (hw : ‖w‖ < R) (hn : w ≠ 0) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hi : ∀ r ∈ Ioo ‖w‖ R, InjOn (boundary r w f) (Ico 0 (2 * Real.pi))) :
    ‖f 0 - f w‖ ≤ cost w R := by
  apply ge_of_tendsto ((cost_cont hw).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R)))
  filter_upwards [Ioo_mem_nhdsLT hw] with r hr
  have ha := hf.mono (closedBall_subset_ball hr.2)
  exact oscillation hr.1 ha (area_lt_cost hr.1 hn ha
    (fun s hs => hi s ⟨hs.1, hs.2.trans_lt hr.2⟩)).le

end LeanLibrary.Golusin
