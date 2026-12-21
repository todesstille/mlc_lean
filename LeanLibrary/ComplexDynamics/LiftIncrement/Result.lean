module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Input
public import LeanLibrary.ComplexDynamics.LiftIncrement.Endpoint
public import LeanLibrary.ComplexDynamics.LiftIncrement.Denominator
public import LeanLibrary.ComplexDynamics.LiftIncrement.Quotient
public import LeanLibrary.ComplexDynamics.LiftIncrement.Branch
public import LeanLibrary.ComplexDynamics.LiftIncrement.Logarithm
public import LeanLibrary.ComplexDynamics.LiftIncrement.Analytic
public import LeanLibrary.ComplexDynamics.LiftIncrement.LogTurn
public import LeanLibrary.ComplexDynamics.LiftIncrement.Origin
public import LeanLibrary.ComplexDynamics.LiftIncrement.InverseLog
public import LeanLibrary.ComplexDynamics.LiftIncrement.Second
public import LeanLibrary.ComplexDynamics.LiftIncrement.Exponential

public section
noncomputable section

namespace LeanLibrary.LiftIncrement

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

variable {h : ℂ → ℂ} {a z : ℂ}

theorem denom (hi : Input h a) (hz : z ∈ localDisk) :
    1/2 ≤ ‖1 + z * cofactor h (turn a) z‖ ∧ 1 + z * cofactor h (turn a) z ≠ 0 :=
  denom_bound hz ((factor_data hi.base hi.window_mem).bound z hz)

theorem quotient_control (hi : Input h a) (hz : z ∈ localDisk) :
    ‖quotient h a z - 1‖ ≤ 32 * ‖fixedPt h a‖ ∧ ‖quotient h a z - 1‖ < 1/2 ∧
      quotient h a z ∈ Complex.slitPlane ∧ quotient h a z ≠ 0 := by
  have hb : ‖quotient h a z - 1‖ ≤ 32 * ‖fixedPt h a‖ :=
    quotient_size (denom hi hz).1 ((factor_data hi.base hi.window_mem).bound z hz)
  exact ⟨hb,branch_disk (fixed_location hi).2 hb⟩

theorem increment_analytic (hi : Input h a) : AnalyticOnNhd ℂ (increment h a) localDisk :=
  increment_holomorphic hi (fun _ hz => (denom hi hz).2)
    (fun _ hz => (quotient_control hi hz).2.2.1)

theorem increment_bounded (hi : Input h a) (hz : z ∈ localDisk) : ‖increment h a z‖ ≤ 1920 :=
  increment_size hi (quotient_control hi hz).1 (quotient_control hi hz).2.1

theorem increment_ends (hi : Input h a) :
    increment h a 0 = 1 ∧ increment h a (fixedPt h a) = -beta h a / a :=
  ⟨increment_zero hi (log_turn hi.small),
    increment_second hi (log_inverse (log_disk hi.window_mem (second_size hi.base hi.window_mem)).1)⟩

end LeanLibrary.LiftIncrement
