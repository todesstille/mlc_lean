module

public import LeanLibrary.ComplexDynamics.FixedPointFactor.Defs

public section

namespace LeanLibrary.FixedPointFactor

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
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection

theorem factor_norm {h : ℂ → ℂ} {l z : ℂ} (hl : l ∈ window)
    (hb : 3/4 ≤ ‖dslope (slopeMap h) (source h l) (l*z)‖ ∧
      ‖dslope (slopeMap h) (source h l) (l*z)‖ ≤ 4) :
    3/16 ≤ ‖cofactor h l z‖ ∧ ‖cofactor h l z‖ ≤ 16 := by
  -- BEGIN PROOF
  obtain ⟨_, hlower, hupper, _⟩ := window_bounds hl
  have hsqL := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlower 2
  have hsqU := pow_le_pow_left₀ (norm_nonneg l) hupper 2
  have hlow := mul_le_mul hsqL hb.1 (by norm_num) (sq_nonneg ‖l‖)
  have hhigh := mul_le_mul hsqU hb.2 (norm_nonneg _) (sq_nonneg (2 : ℝ))
  rw [cofactor, norm_mul, norm_pow]
  constructor
  · norm_num at hlow ⊢
    exact hlow
  · norm_num at hhigh ⊢
    exact hhigh
  -- END PROOF

end LeanLibrary.FixedPointFactor
