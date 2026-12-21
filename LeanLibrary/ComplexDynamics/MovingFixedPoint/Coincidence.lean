module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Defs

public section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

theorem point_zero {H : Family} {L : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Varies H L U) (ha : a ∈ U) :
    point H L a = 0 ↔ L a = 1 := by
  -- BEGIN PROOF
  obtain ⟨_, hl, hu⟩ := FixedPointSplitting.size (h.base a ha) (h.range ha)
  exact sigma_zero_iff hl hu
  -- END PROOF

end LeanLibrary.MovingFixedPoint
