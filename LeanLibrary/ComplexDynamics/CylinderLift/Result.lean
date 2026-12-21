module

public import LeanLibrary.ComplexDynamics.CylinderLift.Project
public import LeanLibrary.ComplexDynamics.CylinderLift.Lift
public import LeanLibrary.ComplexDynamics.CylinderLift.Algebra
public import LeanLibrary.ComplexDynamics.CylinderLift.Regular
public import LeanLibrary.ComplexDynamics.CylinderLift.Analytic
public import LeanLibrary.ComplexDynamics.CylinderLift.Period
public import LeanLibrary.ComplexDynamics.CylinderLift.Injective
public import LeanLibrary.ComplexDynamics.CylinderLift.Cancel
public import LeanLibrary.ComplexDynamics.CylinderLift.Domain
public import LeanLibrary.ComplexDynamics.CylinderLift.Restrict

public section
noncomputable section

namespace LeanLibrary.CylinderLift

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

variable {h : ℂ → ℂ} {a w : ℂ}

theorem commutes (hi : Input h a) (hw : w ∈ liftDomain h a) :
    liftMap h a w ∈ regularSet a ∧ tau a (fixedPt h a) (liftMap h a w) =
      twist h (turn a) (tau a (fixedPt h a) w) := by
  let z := tau a (fixedPt h a) w
  have hz : z ∈ localDisk := hw.2
  have hf := factor_data hi.base hi.window_mem
  apply regular_output (fixed_location hi).1
  rw [factor_lift hi hw,hf.identity]
  exact semiconjugacy_product (tau_equation (s := fixedPt h a) hw.1) (denom hi hz).2
    (quotient_control hi hz).2.2.2 rfl

theorem cylinder_lift (hi : Input h a) : IsLift h a (liftDomain h a) :=
  ⟨lift_holomorphic hi,lift_inj (twisted_local_inj hi) (fun _ hw => (commutes hi hw).2),
    fun _ hw => hw.1,fun _ hw => (commutes hi hw).1,
    fun _ hw => (commutes hi hw).2,lift_period hi⟩

end LeanLibrary.CylinderLift
