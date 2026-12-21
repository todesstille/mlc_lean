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

theorem two_observations {x y z : ℂ} {d : ℝ} (he : 2*d < ‖y-z‖) :
    d < ‖x-z‖ ∨ d < ‖x-y‖ := by
  -- BEGIN PROOF
  by_cases hx : d < ‖x-z‖
  · exact Or.inl hx
  · right
    have hh := norm_sub_le (y-x) (z-x)
    rw [show (y-x) - (z-x) = y-z by ring, norm_sub_rev y x, norm_sub_rev z x] at hh
    linarith [le_of_not_gt hx]
  -- END PROOF

end LeanLibrary.PeriodDrift
