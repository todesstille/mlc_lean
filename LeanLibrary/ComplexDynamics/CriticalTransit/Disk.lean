module

public import LeanLibrary.ComplexDynamics.LiftPassage.Result
public import LeanLibrary.ComplexDynamics.FatouRange.Result

/-! Uniform bounds and coverage for any univalent disk, in the coordinates of the original map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

structure Disk (f : ℂ → ℂ) (w : ℂ) (R : ℝ) : Prop where
  positive : 0 < R
  analytic : AnalyticOnNhd ℂ f (ball w R)
  injective : InjOn f (ball w R)

theorem Disk.regular (d : Disk f w R) : deriv f w ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (d.analytic _ (mem_ball_self d.positive))).mp
    ⟨_,ball_mem_nhds _ d.positive,d.injective⟩

theorem Disk.schlicht {ψ : ℂ → ℂ} (h : Disk ψ w R) : IsSchlicht (rescale ψ w R) := by
  have hr := h.positive
  have hd := h.regular
  obtain ⟨hm,hi⟩ := rescale_maps (w := w) hr
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn := mul_ne_zero hR hd
  have ha (z : ℂ) : HasDerivAt (fun t : ℂ => w + R * t) (R : ℂ) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (R : ℂ)).const_add w
  have hres (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt (rescale ψ w R)
        (deriv ψ (w + R * z) * R / (R * deriv ψ w)) z :=
    ((((h.analytic _ (hm hz)).differentiableAt.hasDerivAt).comp z (ha z)).sub_const
      (ψ w)).div_const (R * deriv ψ w)
  refine Complex.isSchlicht_iff.mpr ⟨fun z hz => (hres z hz).differentiableAt.differentiableWithinAt,
    ?_, by simp [rescale], ?_⟩
  · intro x hx y hy he
    change (ψ (w + R * x) - ψ w) / (R * deriv ψ w) =
      (ψ (w + R * y) - ψ w) / (R * deriv ψ w) at he
    exact hi (h.injective (hm hx) (hm hy) (sub_left_inj.mp ((div_left_inj₀ hn).mp he)))
  · rw [(hres 0 (mem_ball_self zero_lt_one)).deriv]
    simp only [mul_zero, add_zero]
    rw [mul_comm (deriv ψ w), div_self hn]

theorem Disk.bounds (d : Disk f w R) (hz : z ∈ ball w R) :
    ‖z-w‖*‖deriv f w‖/4 ≤ ‖f z - f w‖ ∧
    ‖f z - f w‖*(1-‖z-w‖/R)^2 ≤ ‖z-w‖*‖deriv f w‖ := by
  have hr := d.positive
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : ‖(z-w)/(R:ℂ)‖ = ‖z-w‖/R := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hl : ‖z-w‖/R < 1 := (div_lt_one hr).mpr (by rwa [← dist_eq_norm])
  have ht := Complex.norm_bounds_of_isSchlicht d.schlicht
    (mem_ball_zero_iff.mpr (he.trans_lt hl))
  simp only [rescale,mul_div_cancel₀ _ hn,add_sub_cancel,he,norm_div,norm_mul,norm_real,
    Real.norm_eq_abs,abs_of_pos hr] at ht
  have hd := norm_pos_iff.mpr d.regular
  have hh : 0 ≤ ‖z-w‖/R := by positivity
  have hb : (1+‖z-w‖/R)^2 ≤ 4 := by nlinarith
  obtain ⟨ha,hc⟩ := ht
  have hu := (div_le_div_iff₀ (by positivity) (by positivity)).mp ha
  have hv := (div_le_div_iff₀ (by positivity) (sq_pos_of_pos (by linarith))).mp hc
  rw [div_mul_eq_mul_div,mul_comm R,← mul_assoc,mul_div_cancel_right₀ _ hr.ne'] at hu hv
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (f z-f w))],hv⟩

theorem Disk.cover (d : Disk f w R) (hd : 1/2 ≤ ‖deriv f w‖) :
    ball (f w) (R/8) ⊆ f '' ball w R := by
  intro y hy
  rw [mem_ball,dist_eq_norm] at hy
  have hr := d.positive
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') d.regular
  have ht : (y-f w)/((R:ℂ)*deriv f w) ∈ ball (0:ℂ) (1/4) := by
    rw [mem_ball_zero_iff,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn),norm_mul,norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    nlinarith
  obtain ⟨v,hv,he⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht d.schlicht ht
  exact ⟨_,(rescale_maps (w := w) hr).1 hv,sub_left_inj.mp ((div_left_inj₀ hn).mp he)⟩

end LeanLibrary.CriticalTransit
