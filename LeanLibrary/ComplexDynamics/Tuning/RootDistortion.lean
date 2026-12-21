module

public import LeanLibrary.ComplexDynamics.Tuning.RootRadial

/-! Uniform quadratic control of the logarithmic error in straightening. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization
open LeanLibrary.ParabolicRoots LeanLibrary.BoundaryExtension LeanLibrary.CardioidPortrait
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.ReturnFilledSet LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnLocus LeanLibrary.CanonicalRays

variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open Bornology LeanLibrary.FixedPairUniqueness

variable {B : ℝ}

theorem LocalChartBound.cardioid (h : LocalChartBound α β m c d B) (hd : d ∈ closure mainCardioid) :
    ∃ z, OtherFixed α β m c z ∧ d = cardioidParam (value (m+1) (c,z)) := by
  obtain ⟨_,x,y,U,D,V,M,H,hH,_⟩ := h
  rw [← M.thick.exactSet] at hH
  obtain ⟨t,ht,he⟩ := closed_cardioid_image.symm.subset hd
  have hf : quadraticMap d (t/2) = t/2 := by
    change (t/2)^2 + d = t/2
    rw [← he,cardioidParam]
    ring
  obtain ⟨z,hz,hz'⟩ := hH.topological.filled_image.symm.subset
    (cycle_filled one_pos (show IsPeriodicPt _ 1 (t/2) from hf))
  have hv : value 1 (d,H z) = t := by
    change deriv (quadraticMap d) (H z) = t
    rw [deriv_quadraticMap,hz']
    ring
  rw [← hz'] at hf
  obtain ⟨hh,hh'⟩ := pull_multiplier hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp M.filled_set.2.2.1.onto.subset) hz one_pos
    (minimalPeriod_eq_one_iff_isFixedPt.mpr hf) hv (disk_norm ht)
  rw [iterate_one] at hh hh'
  refine ⟨z,⟨x,y,U,D,V,M,by rwa [← M.thick.exactSet],?_,hh⟩,
    by rw [show value (m+1) (c,z) = t from hh',he]⟩
  rintro rfl
  exact M.repels.not_ge (hh'.symm ▸ disk_norm ht)

/-- This estimate is uniform over all hybrid charts and arbitrary targets.
The constant depends on the wake, independently of the chosen chart. -/
theorem local_root_distortion (hw : WakeData α β m w) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ c in 𝓝[≠] w, ∀ d B, StraightensTo α β m w c d →
      LocalChartBound α β m c d B → ∃ z, OtherFixed α β m c z ∧ ∃ e : ℂ,
        d = cardioidParam (value (m+1) (c,z) * Complex.exp e) ∧
        ‖e‖ ≤ (B-1) * M * ‖value (m+1) (c,z)-1‖^2 := by
  obtain ⟨M,hM,h⟩ := root_radial hw
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with c hc d B hd hb
  have hp := sub_nonneg.mpr hb.1
  by_cases ht : d ∈ closure mainCardioid
  · obtain ⟨z,hz,he⟩ := hb.cardioid ht
    exact ⟨z,hz,0,by rwa [Complex.exp_zero,mul_one],by rw [norm_zero]; positivity⟩
  obtain ⟨z,hz,e,he,hb'⟩ := hb.transfer
  exact ⟨z,hz,e,he,hb'.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc (hd.no_attractor hw ht) z hz) hp)⟩

theorem cusp_difference (t : ℂ) : cardioidParam t - 1/4 = -(t-1)^2/4 := by
  unfold cardioidParam
  ring

theorem cusp_displacement {t e : ℂ} (ht : ‖t‖ ≤ 2)
    (hd : d ∈ mandelbrotSet) (he : d = cardioidParam (t * Complex.exp e)) :
    ‖d-1/4‖ ≤ ‖t-1‖^2 + 8*‖e‖^2 := by
  by_cases hn : ‖e‖ ≤ 1
  · have hh : ‖t * Complex.exp e - 1‖ ≤ 4*‖e‖+‖t-1‖ := by
      rw [show t * Complex.exp e - 1 = t*(Complex.exp e-1)+(t-1) by ring]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_mul]
      exact (mul_le_mul ht (Complex.norm_exp_sub_one_le hn) (norm_nonneg _) (by norm_num)).trans
        (by linarith)
    rw [he,cusp_difference,norm_div,norm_neg,norm_pow,Complex.norm_ofNat]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (4*‖e‖-‖t-1‖)]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_one,Complex.norm_ofNat]
    nlinarith [norm_le_two_of_mem_mandelbrotSet hd,sq_nonneg ‖t-1‖]

theorem ChartBound.cardioid (h : ChartBound α β m c d B) (hd : d ∈ closure mainCardioid) :
    ∃ z, OtherFixed α β m c z ∧ d = cardioidParam (value (m+1) (c,z)) :=
  h.localize.cardioid hd

theorem root_distortion (hw : WakeData α β m w) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ c in 𝓝[≠] w, ∀ d B, StraightensTo α β m w c d →
      ChartBound α β m c d B → ∃ z, OtherFixed α β m c z ∧ ∃ e : ℂ,
        d = cardioidParam (value (m+1) (c,z) * Complex.exp e) ∧
        ‖e‖ ≤ (B-1) * M * ‖value (m+1) (c,z)-1‖^2 := by
  obtain ⟨M,hM,he⟩ := local_root_distortion hw
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with c hc d B hd hb using hc d B hd hb.localize

end LeanLibrary.Tuning
