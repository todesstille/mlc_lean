module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Defs

public section

namespace LeanLibrary.PeriodDrift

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
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds
open LeanLibrary.QuadraticDisplacement

theorem transfer_pair {a b : ℝ} {w u : ℂ} {d : ℝ} (hu : u.im = w.im)
    (ha : displacement a u = displacement a w)
    (hb : displacement b u = displacement b (halfShift b w))
    (h : d < ‖displacement a w - displacement b w‖ ∨
      d < ‖displacement a w - displacement b (halfShift b w)‖) :
    ∃ v : ℂ, v.im = w.im ∧ d < ‖liftMap Qzero a v - liftMap Qzero b v‖ := by
  -- BEGIN PROOF
  rcases h with hw | hu'
  · exact ⟨w, rfl, by simpa only [difference_displacement] using hw⟩
  · exact ⟨u, hu, by simpa only [difference_displacement, ha, hb] using hu'⟩
  -- END PROOF

end LeanLibrary.PeriodDrift
