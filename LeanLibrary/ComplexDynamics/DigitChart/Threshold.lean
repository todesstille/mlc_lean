module

public import LeanLibrary.ComplexDynamics.DigitChart.Defs

public section

namespace LeanLibrary.DigitChart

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
open LeanLibrary.RotationInverse

theorem eventually_large {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, ∀ m : ℂ, B < ‖m‖ → Large r m := by
  -- BEGIN PROOF
  refine ⟨max 2 (max (2 / targetR r) (4 * errDigit r)), ?_⟩
  intro m hm
  have hb : (2 : ℝ) < ‖m‖ := lt_of_le_of_lt (le_max_left _ _) hm
  have hm' := lt_of_le_of_lt (le_max_right _ _) hm
  have ht : 0 < targetR r := by unfold targetR scaleR; positivity
  have hp : (2 : ℝ) / targetR r < ‖m‖ := lt_of_le_of_lt (le_max_left _ _) hm'
  have hf := (div_lt_iff₀ ht).mp hp
  refine ⟨hb, (div_lt_iff₀ (by linarith : 0 < ‖m‖)).mpr ?_,
    lt_of_le_of_lt (le_max_right _ _) hm'⟩
  simpa only [mul_comm] using hf
  -- END PROOF

end LeanLibrary.DigitChart
