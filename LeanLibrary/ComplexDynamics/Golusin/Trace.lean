module

public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import LeanLibrary.ComplexDynamics.Golusin.Pair

/-! The boundary pairing of traces of holomorphic functions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

def traceOn (r : ℝ) (f : ℂ → ℂ) (t : ℝ) := f (circleMap 0 r t)

theorem trace_deriv (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (t : ℝ) :
    HasDerivAt (traceOn r f) (circleMap 0 r t * I * deriv f (circleMap 0 r t)) t :=
  ((hf _ (circleMap_mem_closedBall 0 hr t)).differentiableAt.hasDerivAt).scomp t
    (hasDerivAt_circleMap 0 r t)

theorem trace_loop (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    Loop (traceOn r f) := by
  refine ⟨fun t => (trace_deriv hr hf t).differentiableAt, ?_, ?_⟩
  · rw [show deriv (traceOn r f) = fun t => circleMap 0 r t * I * deriv f (circleMap 0 r t)
      from funext fun t => (trace_deriv hr hf t).deriv]
    exact ((continuous_circleMap 0 r).mul continuous_const).mul
      (hf.deriv.continuousOn.comp_continuous (continuous_circleMap 0 r)
        (circleMap_mem_closedBall 0 hr))
  · unfold traceOn
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]

theorem trace_orthogonal (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 r)) :
    pair (fun t => conj (traceOn r g t)) (traceOn r f) = 0 := by
  have hc := ((hg.mul hf.deriv).differentiableOn.diffContOnCl_ball
    (Subset.refl _)).circleIntegral_eq_zero hr
  rw [pair, ← hc, circleIntegral]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(trace_deriv hr hf t).deriv, deriv_circleMap, starRingEnd_self_apply]
  simp only [smul_eq_mul, traceOn]
  ring

local instance twoPiPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem trace_negative (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    {n : ℤ} (hn : n < 0) : fourierCoeffOn Real.two_pi_pos (traceOn r f) n = 0 := by
  let g : ℂ → ℂ := fun z => f (r * z)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := by
    refine hf.comp (analyticOnNhd_const.mul analyticOnNhd_id) ?_
    intro z hz
    simp only [mem_closedBall, dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg hr] at hz ⊢
    exact mul_le_of_le_one_right hr hz
  have h := (hg.differentiableOn.diffContOnCl_ball (Subset.refl _)).fourierCoeff_comp_toCircle_eq_zero hn
  rw [TauCeti.fourierCoeff_comp_toCircle] at h
  convert h using 2
  funext t
  simp [traceOn, circleMap, g]

theorem trace_nonneg (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    0 ≤ area (traceOn r f) := by
  have h := trace_loop hr hf
  have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos h.ac
    (Eventually.of_forall fun θ _ => (h.diff θ).hasDerivAt) h.close
    ((h.velocity.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
  rw [h.signed]
  refine mul_nonneg (by norm_num) (harea.nonneg fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · simp [trace_negative hr hf hn]
  · have : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    positivity

theorem trace_bound (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 r))
    (ha : area (traceOn r f) ≤ area (traceOn r g)) (hc : ‖c‖ = 1) :
    (conj c * pair (traceOn r g) (traceOn r f)).im ≤ area (traceOn r g) := by
  have h := trace_nonneg hr (hf.sub ((analyticOnNhd_const (v := c)).mul hg))
  change 0 ≤ area (fun t => traceOn r f t - c * traceOn r g t) at h
  rw [(trace_loop hr hf).area_sub_unit (trace_loop hr hg) hc] at h
  linarith

theorem trace_area_continuous (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    ContinuousOn (fun r => area (traceOn r f)) (Icc 0 R) := by
  let Z : Icc 0 R × ℝ → ℂ := fun p => circleMap 0 p.1.val p.2
  have hc : Continuous Z := by unfold Z circleMap; fun_prop
  have hm : ∀ p, Z p ∈ closedBall (0 : ℂ) R := fun p =>
    closedBall_subset_closedBall p.1.property.2 (circleMap_mem_closedBall 0 p.1.property.1 p.2)
  have hc₁ := hf.continuousOn.comp_continuous hc hm
  have hc₂ := hf.deriv.continuousOn.comp_continuous hc hm
  let Q : Icc 0 R → ℝ → ℂ := fun r t =>
    conj (f (Z (r,t))) * (Z (r,t) * I * deriv f (Z (r,t)))
  have hQ : Continuous (uncurry Q) :=
    (continuous_star.comp hc₁).mul ((hc.mul continuous_const).mul hc₂)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hQ (continuous_const (y := 2 * Real.pi))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Complex.continuous_im.comp hi).congr ?_
  intro r
  change (∫ t in (0:ℝ)..2 * Real.pi, Q r t).im = (pair (traceOn r.val f) _).im
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(trace_deriv r.property.1 (hf.mono (closedBall_subset_closedBall r.property.2)) t).deriv]
  rfl

end LeanLibrary.Golusin
