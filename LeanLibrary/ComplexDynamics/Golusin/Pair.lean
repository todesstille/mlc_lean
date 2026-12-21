module

public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.Complex.PlaneSeparation.Area
public import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
public import TauCeti.Analysis.Fourier.AreaEnergy
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
public import TauCeti.Topology.JordanCurve.Interval
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem

/-! Complex boundary pairing and the sign of a simple closed curve. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

/-- Regularity needed for integration by parts on a closed parametrized curve. -/
structure Loop (γ : ℝ → ℂ) : Prop where
  diff : Differentiable ℝ γ
  velocity : Continuous (deriv γ)
  close : γ 0 = γ (2 * Real.pi)

def pair (γ η : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ in 0..2 * Real.pi, conj (γ t) * deriv η t

def area (γ : ℝ → ℂ) : ℝ := (pair γ γ).im

theorem Loop.ac (h : Loop γ) :
    AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
  (contDiff_one_iff_deriv.mpr ⟨h.diff, h.velocity⟩).contDiffOn.absolutelyContinuousOnInterval

theorem Loop.integrable (h : Loop γ) (k : Loop η) :
    IntervalIntegrable (fun t => conj (γ t) * deriv η t) volume 0 (2 * Real.pi) :=
  ((continuous_star.comp h.diff.continuous).mul k.velocity).intervalIntegrable _ _

theorem Loop.signed (h : Loop γ) :
    area γ = 2 * TauCeti.signedArea γ 0 (2 * Real.pi) := by
  unfold area pair
  rw [TauCeti.signedArea_def, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have ht := imCLM.intervalIntegral_comp_comm (h.integrable h)
  simp only [imCLM_apply] at ht
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro t _
  simp [mul_im, sub_eq_add_neg]

theorem Loop.area_ne (h : Loop γ) (hinj : InjOn γ (Ico 0 (2 * Real.pi))) : area γ ≠ 0 := by
  have hJ : TauCeti.IsJordanCurve (γ '' uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    exact TauCeti.isJordanCurve_image_Icc Real.two_pi_pos
      h.diff.continuous.continuousOn h.close hinj
  have hpos := hJ.measureReal_filledHull_sdiff_pos
  have habs := h.ac.abs_signedArea_eq_volume_real Real.two_pi_pos h.close hinj
  rw [h.signed]
  intro hz
  rw [(mul_eq_zero.mp hz).resolve_left (by norm_num), abs_zero] at habs
  linarith

theorem Loop.conj_deriv (h : Loop γ) (t : ℝ) :
    HasDerivAt (fun s => conj (γ s)) (conj (deriv γ t)) t :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h.diff t).hasDerivAt

theorem Loop.reflect (h : Loop γ) : Loop (fun s => conj (γ s)) := by
  refine ⟨fun t => (h.conj_deriv t).differentiableAt, ?_, congrArg _ h.close⟩
  rw [show deriv (fun s => conj (γ s)) = fun s => conj (deriv γ s) from
    funext fun s => (h.conj_deriv s).deriv]
  exact continuous_star.comp h.velocity

theorem Loop.sub (h : Loop γ) (k : Loop η) : Loop (fun s => γ s - η s) := by
  refine ⟨h.diff.sub k.diff, ?_, by rw [h.close, k.close]⟩
  rw [show deriv (fun s => γ s - η s) = fun s => deriv γ s - deriv η s from
    funext fun s => ((h.diff s).hasDerivAt.sub (k.diff s).hasDerivAt).deriv]
  exact h.velocity.sub k.velocity

theorem Loop.scale (h : Loop γ) (c : ℂ) : Loop (fun s => c * γ s) := by
  refine ⟨h.diff.const_mul c, ?_, by rw [h.close]⟩
  rw [show deriv (fun s => c * γ s) = fun s => c * deriv γ s from
    funext fun s => ((h.diff s).hasDerivAt.const_mul c).deriv]
  exact h.velocity.const_mul c

theorem Loop.parts (h : Loop γ) (k : Loop η) :
    pair γ η = -(∫ t : ℝ in 0..2 * Real.pi, conj (deriv γ t) * η t) := by
  have hi : IntervalIntegrable (fun t => conj (deriv γ t) * η t) volume 0 (2 * Real.pi) :=
    ((continuous_star.comp h.velocity).mul k.diff.continuous).intervalIntegrable _ _
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (h.conj_deriv t).mul (k.diff t).hasDerivAt) (hi.add (h.integrable k))
  simp only [Pi.mul_apply] at hs
  rw [intervalIntegral.integral_add hi (h.integrable k), h.close, k.close, sub_self] at hs
  exact eq_neg_of_add_eq_zero_right hs

theorem Loop.swap (h : Loop γ) (k : Loop η) : pair γ η = -conj (pair η γ) := by
  rw [h.parts k]
  have ht := conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (k.integrable h)
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at ht
  unfold pair
  rw [← ht]
  simp [mul_comm]

theorem Loop.reflect_pair (h : Loop γ) :
    pair (fun t => conj (γ t)) (fun t => conj (γ t)) = conj (pair γ γ) := by
  have ht := conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (h.integrable h)
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply] at ht
  unfold pair
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  erw [(h.conj_deriv t).deriv, map_mul]

theorem Loop.pair_sub (h : Loop γ) (k : Loop η) :
    pair (fun t => γ t - η t) (fun t => γ t - η t) =
      (pair γ γ - pair γ η) - (pair η γ - pair η η) := by
  unfold pair
  rw [← intervalIntegral.integral_sub (h.integrable h) (h.integrable k),
    ← intervalIntegral.integral_sub (k.integrable h) (k.integrable k),
    ← intervalIntegral.integral_sub ((h.integrable h).sub (h.integrable k))
      ((k.integrable h).sub (k.integrable k))]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  erw [((h.diff t).hasDerivAt.sub (k.diff t).hasDerivAt).deriv, map_sub]
  ring

theorem Loop.area_sub_reflect (h : Loop γ) (k : Loop η)
    (hz : pair (fun t => conj (η t)) γ = 0) :
    area (fun t => γ t - conj (η t)) = area γ - area η := by
  unfold area
  rw [h.pair_sub k.reflect, h.swap k.reflect, hz, k.reflect_pair]
  simp [sub_eq_add_neg]

theorem scale_pair (c : ℂ) : pair (fun t => c * γ t) η = conj c * pair γ η := by
  unfold pair
  rw [← intervalIntegral.integral_const_mul]
  simp [mul_assoc]

theorem Loop.area_sub_unit (h : Loop γ) (k : Loop η) (hc : ‖c‖ = 1) :
    area (fun t => γ t - c * η t) =
      area γ + area η - 2 * (conj c * pair η γ).im := by
  have ht : pair (fun t => c * η t) (fun t => c * η t) = pair η η := by
    rw [scale_pair, k.swap (k.scale c), scale_pair, map_mul, starRingEnd_self_apply,
      ← mul_neg, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, normSq_eq_norm_sq,
      hc, one_pow, ofReal_one, one_mul, ← k.swap k]
  unfold area
  rw [h.pair_sub (k.scale c), h.swap (k.scale c), ht, scale_pair]
  simp only [sub_im, neg_im, conj_im]
  ring

end LeanLibrary.Golusin
