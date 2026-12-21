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

theorem point_fixed {H : Family} {L : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Varies H L U) (ha : a ∈ U) :
    moving H L a (point H L a) = point H L a := by
  -- BEGIN PROOF
  have hs := source_data (h.base a ha) (h.range ha)
  have hn := (window_bounds (h.range ha)).1
  exact sigma_fixed (h.base a ha) hn hs (sigma_germ hs hn).2
  -- END PROOF

end LeanLibrary.MovingFixedPoint
