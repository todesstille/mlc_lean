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

theorem turn_varies {r : ℝ} {H : Family} (hr : SmallAngles r) (hh : HolomorphicBase H r)
    (ht : AnalyticOnNhd ℂ turn univ) : Varies H turn (ball 0 r) := by
  -- BEGIN PROOF
  exact ⟨isOpen_ball, hh.base, ht.mono (subset_univ _), hr.range, hh.joint⟩
  -- END PROOF

end LeanLibrary.LogarithmicRotation
