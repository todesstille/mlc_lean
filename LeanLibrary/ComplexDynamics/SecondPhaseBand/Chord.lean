module

public import LeanLibrary.ComplexDynamics.SecondPhaseBand.Disc

/-! SecondPhaseBand — Chord. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseBand


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

theorem compare (hm : 1 ≤ (m:ℝ)) (he : ‖e‖ = 1)
    (hu : 3 * ((m:ℝ)^2 * dist u (e/m)) ≤ m) :
    1 ≤ 2*((m:ℝ)*‖u‖) ∧ (m:ℝ)*‖u‖ ≤ 2 := by
  have hm' : (0:ℝ) < m := by linarith
  have hv : ‖e/(m:ℂ)‖ = 1/m := by rw [norm_div,he,Complex.norm_natCast]
  have hh : 3*((m:ℝ)*dist u (e/m)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm'
    linarith
  have hl := dist_triangle u (e/(m:ℂ)) 0
  have hr := dist_triangle (e/(m:ℂ)) u 0
  rw [dist_zero_right,dist_zero_right,hv] at hl
  rw [dist_zero_right,dist_zero_right,hv,dist_comm (e/(m:ℂ))] at hr
  have h₁ := mul_le_mul_of_nonneg_left hl hm'.le
  have h₂ := mul_le_mul_of_nonneg_left hr hm'.le
  have h₃ : (m:ℝ)*(1/(m:ℝ)) = 1 := by field_simp
  constructor <;> linarith

theorem phase_chord (hm : 0 < m) (hu : u ≠ 0) :
    ‖(m:ℂ)-e/u‖ * ((m:ℝ)*‖u‖) = (m:ℝ)^2 * dist u (e/m) := by
  have hh : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hx : ((m:ℂ)-e/u)*u = m*(u-e/m) := by field_simp
  rw [mul_comm (m:ℝ) ‖u‖,← mul_assoc,← norm_mul,hx,norm_mul,Complex.norm_natCast,dist_eq_norm]
  ring

theorem phase (hm : 1 ≤ (m:ℝ)) (h : T ≤ m) (he : ‖e‖ = 1)
    (hu : 3 * ((m:ℝ)^2 * dist u (e/m)) ≤ T)
    (hv : T ≤ 42 * ((m:ℝ)^2 * dist u (e/m))) :
    u ≠ 0 ∧ ‖u‖ ≤ 2/(m:ℝ) ∧
      T ≤ 84 * ‖(m:ℂ)-e/u‖ ∧ ‖(m:ℂ)-e/u‖ ≤ T := by
  obtain ⟨hl,hr⟩ := compare hm he (hu.trans h)
  have hm' : (0:ℝ) < m := by linarith
  have hn : u ≠ 0 := by rintro rfl; norm_num at hl
  have h₁ := mul_le_mul_of_nonneg_left hl (norm_nonneg ((m:ℂ)-e/u))
  have h₂ := mul_le_mul_of_nonneg_left hr (norm_nonneg ((m:ℂ)-e/u))
  have h₃ := phase_chord (e := e) (by exact_mod_cast hm' : 0 < m) hn
  refine ⟨hn,(le_div_iff₀' hm').mpr hr,?_,?_⟩ <;> linarith [norm_nonneg ((m:ℂ)-e/u)]

end LeanLibrary.SecondPhaseBand
