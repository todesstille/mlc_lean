module

public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Defs

public section

namespace LeanLibrary.UniformPetalDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet

theorem drift_scaled {q : ℕ} {t : ℝ} {w u V : ℂ} (ht : 0 ≤ t) (hw : w ≠ 0)
    (he : V = (1-u)*w⁻¹)
    (hb : ‖u-((q:ℂ)^2*(t:ℂ)+q*w)‖ ≤ (‖w‖+‖(t:ℂ)‖)/16) :
    Drifts q t w⁻¹ V := by
  -- BEGIN PROOF
  have hdiff : V - ((1 - (q : ℂ)^2 * (t : ℂ)) * w⁻¹ - q) =
      -(u - ((q : ℂ)^2 * (t : ℂ) + q * w)) * w⁻¹ := by
    rw [he]
    field_simp [hw] <;> ring
  have hn : ‖w‖ * ‖w⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hw, norm_one]
  rw [Drifts, hdiff, norm_mul, norm_neg]
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq ?_
  rw [div_mul_eq_mul_div, add_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  -- END PROOF

end LeanLibrary.UniformPetalDrift
