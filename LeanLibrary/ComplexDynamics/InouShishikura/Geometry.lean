module

public import LeanLibrary.ComplexDynamics.InouShishikura.Preparation

public section

namespace LeanLibrary.InouShishikura

open Set Metric Filter
open scoped Topology

/-- Use diskParam z = 4 * Complex.koebeFun (-z/2) for holomorphicity and injectivity. For z ≠ 0
use L (2/z), since the ellipse is contained in the disk of radius 2. At zero use the inserted
point. -/
theorem diskParam_geometry :
    DifferentiableOn ℂ diskParam (ball 0 1) ∧ InjOn diskParam (ball 0 1) ∧
      MapsTo diskParam (ball 0 1) domainV := by
  -- BEGIN PROOF
  have hdiskParam (z : ℂ) : diskParam z = -2 * z / (1 + z / 2) ^ 2 := by
    rfl
  let scale : ℂ → ℂ := fun z ↦ -z / 2
  have hscale : MapsTo scale (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖-z / (2 : ℂ)‖ < 1
    rw [norm_div, norm_neg, Complex.norm_two]
    linarith
  have hdscale : Differentiable ℂ scale :=
    (differentiable_id.neg).div_const 2
  have hkscale (z : ℂ) : diskParam z = 4 * Complex.koebeFun (scale z) := by
    rw [hdiskParam, Complex.koebeFun_def]
    change -2 * z / (1 + z / 2) ^ 2 = 4 * (-z / 2 / (1 - (-z / 2)) ^ 2)
    have hn : -2 * z = 4 * (-(z / 2)) := by ring
    rw [neg_div, sub_neg_eq_add, ← mul_div_assoc, hn]
  refine ⟨?_, ?_, ?_⟩
  · exact ((Complex.isSchlicht_koebeFun.differentiableOn.comp
      hdscale.differentiableOn hscale).const_mul 4).congr (fun z _ ↦ hkscale z)
  · intro z hz w hw h
    rw [hkscale, hkscale] at h
    have h' := Complex.isSchlicht_koebeFun.injOn (hscale hz) (hscale hw)
      (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h)
    exact neg_injective ((div_left_inj₀ (by norm_num : (2 : ℂ) ≠ 0)).mp h')
  · have hellipse {w : ℂ} (hw : w ∈ ellipse) : ‖w‖ < 2 := by
      change ((w.re + 0.18) / 1.24) ^ 2 + (w.im / 1.04) ^ 2 ≤ 1 at hw
      have hre : |(w.re + 0.18) / 1.24| ≤ 1 := by
        apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        rw [sq_abs, one_pow]
        linarith [sq_nonneg (w.im / 1.04)]
      have him : |w.im / 1.04| ≤ 1 := by
        apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        rw [sq_abs, one_pow]
        linarith [sq_nonneg ((w.re + 0.18) / 1.24)]
      have hreb : |w.re| ≤ 1.42 := by
        obtain ⟨hl, hu⟩ := abs_le.mp hre
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1.24)] at hl
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.24)] at hu
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have himb : |w.im| ≤ 1.04 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.04)] at him
        simpa using (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.04)).mp him
      have hre2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.42)).mpr hreb
      have him2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.04)).mpr himb
      rw [sq_abs] at hre2 him2
      apply (sq_lt_sq₀ (norm_nonneg w) (by norm_num : (0 : ℝ) ≤ 2)).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0, hdiskParam, domainV]
    rw [mem_ball_zero_iff] at hz
    have hnorm : 2 < ‖(2 : ℂ) / z‖ := by
      rw [norm_div, Complex.norm_two, lt_div_iff₀ (norm_pos_iff.mpr hz0)]
      linarith
    have hzadd : z + 2 ≠ 0 := by
      intro h
      have heq : z = -(2 : ℂ) := eq_neg_of_add_eq_zero_left h
      rw [heq, norm_neg, Complex.norm_two] at hz
      norm_num at hz
    apply Set.mem_insert_of_mem
    refine ⟨2 / z, fun hw ↦ (not_lt_of_ge hnorm.le) (hellipse hw), ?_⟩
    rw [L, hdiskParam]
    have h₁ : 1 + 2 / z = (z + 2) / z := by field_simp [hz0]
    have h₂ : 1 + z / 2 = (z + 2) / 2 := by ring
    rw [h₁, h₂]
    field_simp [hz0, hzadd]
    ring
  -- END PROOF

end LeanLibrary.InouShishikura
