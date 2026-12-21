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

theorem integer_drift {a : ℝ} (ha : 0 < a) (n : ℕ) (w : ℂ) :
    displacement a (remote a n w) = displacement a w := by
  -- BEGIN PROOF
  have ha₀ : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simpa only [remote, Int.cast_natCast] using (displacement_period ha₀ w (n : ℤ)).1
  -- END PROOF

end LeanLibrary.PeriodDrift
