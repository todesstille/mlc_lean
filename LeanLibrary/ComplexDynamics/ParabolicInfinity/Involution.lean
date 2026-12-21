module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Defs

public section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem invert_twice {A : ℂ} (ha : A ≠ 0) (z : ℂ) : invertAt A (invertAt A z) = z := by
  -- BEGIN PROOF
  simp only [invertAt, mul_neg, inv_neg, neg_neg]
  rw [← div_eq_mul_inv, inv_div]
  exact mul_div_cancel_left₀ z ha
  -- END PROOF

end LeanLibrary.ParabolicInfinity
