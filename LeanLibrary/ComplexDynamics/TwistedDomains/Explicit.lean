module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Defs

public section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem source_parameter : ∃ x : ℂ, 1/5 ≤ ‖x‖ ∧ ‖x‖ ≤ 1/4 ∧ diskParam x = sourcePoint := by
  -- BEGIN PROOF
  let x : ℝ := 10 - 4 * Real.sqrt 6
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hs0 := Real.sqrt_nonneg (6 : ℝ)
  have hsU : Real.sqrt 6 ≤ 49 / 20 := by
    apply (sq_le_sq₀ hs0 (by norm_num)).mp
    rw [hs]
    norm_num
  have hsL : (39 : ℝ) / 16 ≤ Real.sqrt 6 := by
    apply (sq_le_sq₀ (by norm_num) hs0).mp
    rw [hs]
    norm_num
  have hlow : 1 / 5 ≤ x := by dsimp only [x]; linarith
  have hupp : x ≤ 1 / 4 := by dsimp only [x]; linarith
  have hx : 0 < x := by linarith
  have hnorm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have he : (1 + x / 2) ^ 2 = 6 * x := by dsimp only [x]; nlinarith [hs]
  have he' : (1 + (x : ℂ) / 2) ^ 2 = 6 * (x : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg (fun t : ℝ => (t : ℂ)) he
  refine ⟨(x : ℂ), hnorm.symm ▸ hlow, hnorm.symm ▸ hupp, ?_⟩
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [diskParam, he', sourcePoint]
  field_simp [hne]
  norm_num
  -- END PROOF

end LeanLibrary.TwistedDomains
