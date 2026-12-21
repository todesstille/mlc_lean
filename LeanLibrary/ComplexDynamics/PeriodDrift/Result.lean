module

public import LeanLibrary.ComplexDynamics.PeriodDrift.Arithmetic
public import LeanLibrary.ComplexDynamics.PeriodDrift.Choice
public import LeanLibrary.ComplexDynamics.PeriodDrift.Alignment
public import LeanLibrary.ComplexDynamics.PeriodDrift.Height
public import LeanLibrary.ComplexDynamics.PeriodDrift.Parallel
public import LeanLibrary.ComplexDynamics.PeriodDrift.Oscillation
public import LeanLibrary.ComplexDynamics.PeriodDrift.Tolerance
public import LeanLibrary.ComplexDynamics.PeriodDrift.Transfer

public section
noncomputable section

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

variable {b : ℝ} {w : ℂ}

theorem drift_of_oscillation (hb : 0 < b)
    (hl : 0 < ‖displacement b (halfShift b w) - displacement b w‖) : Drift b w := by
  intro C ε hc he
  obtain ⟨n,hn,ha,hab,hgap,hL⟩ := select_gap hb hc he hl
    (fun _ ht => choose_period hb ht) (fun _ hn => nearby_gap hb hn)
  refine ⟨nearby b n,ha,hab,hgap,?_⟩
  apply transfer_pair (same_height _ n w) (integer_drift ha n w) _ (two_observations hL)
  rw [half_alignment hb hn]
  exact integer_drift hb n _

theorem quadratic_drift (hb : 0 < b) (hi : Input Qzero b)
    (hv : halfShift b w ∈ liftDomain Qzero b) (hw : w ∈ liftDomain Qzero b) :
    Drift b w := drift_of_oscillation hb (half_oscillation hi hv hw)

end LeanLibrary.PeriodDrift
