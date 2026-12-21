module

public import LeanLibrary.ComplexDynamics.RotationInverse.Defs

public section

namespace LeanLibrary.RotationInverse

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

theorem recenter {b g : ℂ → ℂ} {r : ℝ} (hz : b 0 = 0)
    (hi : InverseDisk b g (scaleR r)) :
    AnalyticOnNhd ℂ g (ball 0 (targetR r)) ∧ RightInvOn g b (ball 0 (targetR r)) ∧
    MapsTo g (ball 0 (targetR r)) (ball 0 (scaleR r)) := by
  -- BEGIN PROOF
  simpa only [hz, targetR] using And.intro hi.analytic (And.intro hi.right hi.maps)
  -- END PROOF

end LeanLibrary.RotationInverse
