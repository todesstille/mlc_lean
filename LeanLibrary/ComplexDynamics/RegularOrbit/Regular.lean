module

public import LeanLibrary.ComplexDynamics.OrbitComparison.Result

/-! Uniform regularity along the critical petal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RegularOrbit

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z : ℂ → ℂ} {z w a t : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {g j : ℂ → ℂ} {x : ℂ}

theorem shift_target (hw : w ∈ target) : w+1 ∈ target := by
  change 1 ≤ w.re at hw
  change 1 ≤ (w+1).re
  simp [hw.trans' (by norm_num : (0:ℝ) ≤ 1)]

theorem shifted_size (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target) :
    ‖j (w+1)‖ ≤ 2*‖j w‖ := by
  have hh := inverse_chord hg hj (shift_target hw) hw
  rw [add_sub_cancel_left,norm_one] at hh
  linarith [sector_norm (hj.maps hw),norm_le_norm_sub_add (j (w+1)) (j w)]

/-- A lower bound on every secant in the physical petal, up to both ends. -/
theorem physical_separation (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hz : z ∈ target) (hw : w ∈ target) :
    ‖physical j z - physical j w‖ ≤ 20 * ‖f (physical j z) - f (physical j w)‖ := by
  rw [physical_step hf hg hj hz,physical_step hf hg hj hw]
  have hl := (physical_chord hg hj (shift_target hz) (shift_target hw)).1
  rw [add_sub_add_right_eq_sub] at hl
  have he := mul_le_mul (shifted_size hg hj hz) (shifted_size hg hj hw)
    (norm_nonneg _) (by positivity)
  have hz' := norm_pos_iff.mpr (inverse_nonzero hj hz)
  have hw' := norm_pos_iff.mpr (inverse_nonzero hj hw)
  apply le_of_mul_le_mul_right _ (mul_pos hz' hw')
  linarith [mul_le_mul_of_nonneg_left he (norm_nonneg (physical j (z+1)-physical j (w+1))),
    (physical_chord hg hj hz hw).2,norm_nonneg (z-w)]

structure Safe (f : ℂ → ℂ) (x : ℂ) : Prop where
  small : ‖x‖ < 0.172
  regular : 1/20 ≤ ‖deriv f x‖

theorem physical_safe (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hw : w ∈ target) : Safe f (physical j w) := by
  have hb := (physical_bound hj hw).2
  refine ⟨hb,?_⟩
  have hd := ((base_data hf).analytic _ (mem_ball_zero_iff.mpr
    (show ‖physical j w‖ < 1/2 by linarith))).differentiableAt.hasDerivAt
  have he : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), w+u ∈ target ∧ physical j (w+u) ≠ physical j w := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    have hu' : w+u ∈ target := by
      change 1 ≤ w.re at hw
      change 1 ≤ (w+u).re
      rw [add_re,ofReal_re]
      linarith
    exact ⟨hu',fun e => hu.ne' (Complex.ofReal_eq_zero.mp
      (add_eq_left.mp (physical_inj hj hu' hw e)))⟩
  have ht : Tendsto (fun u : ℝ => physical j (w+u)) (𝓝[>] 0) (𝓝[≠] physical j w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,he.mono fun _ h => h.2⟩
    have hv : Tendsto (fun u : ℝ => w+u) (𝓝[>] 0) (𝓝 w) := by
      simpa [Pi.add_def] using (continuousAt_const (y := w) |>.add
        (continuous_ofReal.continuousAt (x := 0))).continuousWithinAt
          (s := Ioi 0) |>.tendsto
    exact (physical_analytic hj w hw).continuousAt.tendsto.comp hv
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).comp ht).norm
  filter_upwards [he] with u hu
  simp only [Function.comp_apply,slope_def_field,norm_div]
  rw [le_div_iff₀ (norm_sub_pos_iff.mpr hu.2)]
  linarith [physical_separation hf hg hj hu.1 hw]

end LeanLibrary.RegularOrbit
