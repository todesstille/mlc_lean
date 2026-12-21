module

public import LeanLibrary.ComplexDynamics.ExteriorBranch.Displacement

/-! Selection of the primary sheet over the unbounded end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorBranch

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

theorem projection_chord (hu : u ≠ 0) :
    ‖project u - ↑‖project u‖‖ = ‖project u‖ * (2 * |u.re|) / ‖u‖ := by
  have hc : conj u ≠ 0 := by simpa
  have he : project u - ↑‖project u‖ = project u * (u + conj u) / conj u := by
    rw [project_norm,← Complex.normSq_eq_norm_sq,ofReal_div,← mul_conj,project]
    push_cast
    field_simp
    ring
  rw [he,add_conj,norm_div,norm_mul,norm_conj,norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem clear_chord (hz : clear 27 z) (hh : 266 ≤ ‖z‖) :
    ‖z‖/4 < ‖z - ↑‖z‖‖ := by
  have hi := abs_im_le_norm (z - ↑‖z‖)
  have hr := abs_re_le_norm (z - ↑‖z‖)
  rw [sub_im,ofReal_im,sub_zero] at hi
  rw [sub_re,ofReal_re,abs_le] at hr
  have hs : Real.sqrt 3 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  unfold clear at hz
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z.im)]

theorem primary (hφ : IsNormalizer φ) (hu : u ∈ X)
    (hz : clear 27 (project (step φ u))) (hh : 266 ≤ ‖project (step φ u)‖) :
    0 < (step φ u).re := by
  by_contra! h
  have hs := clear_chord hz hh
  have hn := step_ne hφ hu
  rw [projection_chord hn,abs_of_nonpos h,lt_div_iff₀ (norm_pos_iff.mpr hn)] at hs
  have hr := real_near hφ hu hh
  nlinarith [mul_lt_mul_of_pos_left hr (show 0 < ‖project (step φ u)‖ by linarith),
    mul_nonneg (norm_nonneg (project (step φ u))) (norm_nonneg (step φ u))]

theorem wedge_norm (z : ℂ) : z.re + Real.sqrt 3 * |z.im| ≤ 2*‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [mul_pow,norm2,add_sq,mul_pow,he,sq_abs]
  have h := sq_nonneg (Real.sqrt 3*z.re - |z.im|)
  rw [sub_sq,mul_pow,he,sq_abs] at h
  linarith

theorem clear_of_near (hz : clear 21 z) (he : ‖w-z‖ < 3) : clear 27 w := by
  have hw := wedge_norm (w-z)
  rw [sub_re,sub_im] at hw
  have ha : |z.im| ≤ |w.im| + |w.im-z.im| := by
    rw [abs_sub_comm];linarith [abs_sub_abs_le_abs_sub z.im w.im]
  unfold clear at *
  linarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 3)]

theorem clear_step (hφ : IsNormalizer φ) (hu : u ∈ X) (he : clear 21 (exterior u)) :
    clear 27 (project (step φ u)) := by
  rcases lt_or_ge ‖project (step φ u)‖ 20 with hh | hh
  · unfold clear
    linarith [Complex.re_le_norm (project (step φ u)),
      mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (project (step φ u)).im)]
  exact clear_of_near he (large_projection hφ hu hh)

theorem conditional_step (hφ : IsNormalizer φ) (hu : u ∈ X) (he : clear 21 (exterior u)) :
    step φ u ∈ X := by
  have hz := clear_step hφ hu he
  refine ⟨step_ne hφ hu,inner hφ hu,hz,?_⟩
  rcases lt_or_ge ‖project (step φ u)‖ 266 with hh | hh
  · exact (mem_slitPlane_iff.mp (step_slit hφ hu)).imp_right fun hi => ⟨hi,hh⟩
  exact Or.inl (primary hφ hu hz hh)

end LeanLibrary.ExteriorBranch
