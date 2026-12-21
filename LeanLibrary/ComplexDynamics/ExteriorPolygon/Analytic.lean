module

public import LeanLibrary.ComplexDynamics.ExteriorPolygon.Coordinate

/-! ExteriorPolygon — Analytic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

theorem analytic_wire (z : ℂ) : AnalyticAt ℂ wire z :=
  (analyticAt_const.mul analyticAt_id).cexp

theorem point_analytic (h : ExteriorChart c G) (hz : 0 < z.re) :
    AnalyticAt ℂ (point G) z := by
  have hw := wire_mem hz
  exact ((h.analytic _ hw.1).div analyticAt_id (show wire z ≠ 0 from hw.2)).comp (analytic_wire _)

theorem point_regular (h : ExteriorChart c G) (hz : 0 < z.re) :
    deriv (point G) z ≠ 0 := by
  have hw := wire_mem hz
  have h₁ := LeanLibrary.ExternalCoordinate.external_regular h
    (isOpen_ball.sdiff isClosed_singleton) hw
  have h₂ : AnalyticAt ℂ (externalPoint G) (wire z) :=
    (h.analytic _ hw.1).div analyticAt_id (show wire z ≠ 0 from hw.2)
  have he : HasDerivAt wire (wire z * (-(2*Real.pi:ℂ))) z := by
    simpa only [wire,mul_one] using! ((hasDerivAt_id' z).const_mul (-(2*Real.pi:ℂ))).cexp
  have hd := HasDerivAt.comp z h₂.differentiableAt.hasDerivAt he
  change deriv (externalPoint G ∘ wire) z ≠ 0
  rw [hd.deriv]
  exact mul_ne_zero h₁ (mul_ne_zero (show wire z ≠ 0 from hw.2)
    (neg_ne_zero.mpr (by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity))))

theorem cover (h : ExteriorChart c G) (hu : u ∈ outside c) :
    ∃ z : ℂ, 0 < z.re ∧ point G z = u := by
  obtain ⟨w,hw,rfl⟩ := h.bijective.surjOn hu
  let z := -Complex.log w / (2*Real.pi:ℂ)
  have hp : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity)
  have he : wire z = w := by
    rw [wire,show -(2*Real.pi:ℂ)*z = Complex.log w by unfold z;field_simp]
    exact Complex.exp_log hw.2
  have ht := mem_ball_zero_iff.mp hw.1
  rw [← he,wire,Complex.norm_exp,Real.exp_lt_one_iff] at ht
  simp at ht
  exact ⟨z,by nlinarith [Real.pi_pos],by rw [point,he]⟩

theorem iterate (h : ExteriorChart c G) (hz : 0 < z.re) (n : ℕ) :
    (quadraticMap c)^[n] (point G z) = point G (advance n z) := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    rw [iterate_succ_apply',ih,advance_succ,point,point]
    have hw := wire_mem (show 0 < (advance n z).re by rw [advance_re];positivity)
    have he (w : ℂ) : wire (2*w) = wire w ^ 2 := by
      rw [wire,wire,show -(2*Real.pi:ℂ)*(2*w) =
        -(2*Real.pi:ℂ)*w + -(2*Real.pi:ℂ)*w by ring,Complex.exp_add,pow_two]
    rw [he]
    exact external_equation hw.2 (h.equation _ hw.1)

theorem opposite (h : ExteriorChart c G) (hz : 0 < z.re) :
    point G (z+I/2) = -point G z := by
  have he : wire (z+I/2) = -wire z := by
    rw [wire,wire,show -(2*Real.pi:ℂ)*(z+I/2) =
      -(2*Real.pi:ℂ)*z + -(Real.pi*I) by ring,Complex.exp_add,Complex.exp_neg,
      Complex.exp_pi_mul_I]
    simp
  rw [point,point,he,external_neg (series_even h.toExternalSeries) (wire_mem hz)]

end LeanLibrary.ExteriorPolygon
