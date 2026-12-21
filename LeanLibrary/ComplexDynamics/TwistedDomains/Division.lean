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

theorem scale_point {l u : ℂ} {B x y : ℝ} (hb : 0 < B) (hn : l ≠ 0)
    (hl : 1 ≤ B * ‖l‖) (hu : ‖l‖ ≤ B) (hx : x ≤ ‖u‖) (hy : ‖u‖ ≤ y) :
    x/B ≤ ‖u/l‖ ∧ ‖u/l‖ ≤ y*B := by
  -- BEGIN PROOF
  have hn' := norm_pos_iff.mpr hn
  rw [norm_div]
  constructor
  · apply (div_le_div_iff₀ hb hn').mpr
    exact (mul_le_mul_of_nonneg_right hx hn'.le).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg u))
  · apply (div_le_iff₀ hn').mpr
    rw [mul_assoc]
    have hnony := (norm_nonneg u).trans hy
    exact hy.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hl hnony)
  -- END PROOF

end LeanLibrary.TwistedDomains
