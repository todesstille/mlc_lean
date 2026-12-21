module

public import LeanLibrary.ComplexDynamics.RepellingWedge.Quadratic

/-! Wedge and radius estimates for the quadratic inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingWedge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

theorem projectedQ (hu : u ∈ X) :
    F Qzero (project (stepQ u)) = project u := by
  rw [F, project,div_div_cancel₀ (by norm_num : (-4:ℂ) ≠ 0),stepQ_projects hu,project]

theorem clear_quad (hz : clear 27 (F Qzero z)) : clear 27 z := by
  rcases lt_or_ge z.re 27 with h | h
  · exact lt_of_lt_of_le h (le_add_of_nonneg_right (by positivity))
  have hs : 6.75 < ‖z‖ := by linarith [Complex.re_le_norm z]
  have hp := ExteriorStep.pole_disk (z := ↑(49/45.5625:ℝ)*(z-6.75)) (norm_one (α := ℂ))
    (show (0:ℝ) ≤ 1.2 by norm_num) (by norm_num [mul_re];linarith)
  rw [ExteriorStep.quad_eq hs] at hz
  apply clear_pullback (d := 7.95) (R := 1.2) hz _ (by norm_num)
  convert hp using 2
  rw [ExteriorStep.quad,map_one,mul_one]
  push_cast
  rw [← div_div]
  norm_num
  ring

theorem bounded (hu : u ∈ X) : ‖u‖^2 < 80 := by
  have hh := hu.2.1
  rw [project_norm,lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu.1))] at hh
  linarith

theorem innerQ (hu : u ∈ X) : 1/20 < ‖project (stepQ u)‖ := by
  have he := stepQ_projects hu
  have hh : ‖Qzero (stepQ u ^ 2)‖ < 80 := by rw [he,norm_pow];exact bounded hu
  have hl := norm_sub_norm_le ((27/16:ℂ)*(stepQ u ^ 2)^2) (-(stepQ u ^ 2))
  rw [sub_neg_eq_add,add_comm,← Qzero,norm_mul,norm_neg,norm_pow,norm_pow] at hl
  norm_num at hl
  rw [project_norm,lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (stepQ_ne hu)))]
  by_contra! h
  nlinarith [sq_nonneg (‖stepQ u‖^2-80)]

theorem stepQ_maps : MapsTo stepQ X X := by
  intro u hu
  refine ⟨stepQ_ne hu,innerQ hu,clear_quad ?_,Or.inl (stepQ_pos hu)⟩
  rw [projectedQ hu]; exact hu.2.2.1

end LeanLibrary.RepellingWedge
