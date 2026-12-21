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

theorem chart_inj {r : ℝ} {b g : ℂ → ℂ} {m : ℂ}
    (ho : ∀ v ∈ ball (0 : ℂ) r, -(b (digit g m v))⁻¹ = v - m) :
    InjOn (digit g m) (ball 0 r) := by
  -- BEGIN PROOF
  intro v hv w hw heq
  have hsub : v - m = w - m := by
    rw [← ho v hv, ← ho w hw, heq]
  exact sub_left_injective (b := m) hsub
  -- END PROOF

end LeanLibrary.DigitChart
