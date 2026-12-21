module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem nontrivial_turn {r : ℝ} (hr : SmallAngles r) {a : ℂ} (ha : a ∈ ball (0 : ℂ) r) (hne : a ≠ 0) :
    turn a ≠ 1 := by
  -- BEGIN PROOF
  intro he
  have hh := hr.lower a ha
  rw [he, sub_self, norm_zero] at hh
  exact hne (norm_le_zero_iff.mp hh)
  -- END PROOF

end LeanLibrary.LogarithmicRotation
