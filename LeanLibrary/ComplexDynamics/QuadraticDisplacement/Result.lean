module

public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Linear
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Constant
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Coefficient
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Mobius
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Quotient
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Exponential
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Period
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Half
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Difference

public section
noncomputable section

namespace LeanLibrary.QuadraticDisplacement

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

variable {a v w : ℂ}

theorem distinct_displacement (hi : Input Qzero a)
    (hv : v ∈ liftDomain Qzero a) (hw : w ∈ liftDomain Qzero a) :
    displacement a v = displacement a w ↔ ∃ n : ℤ, v = w + n/a := by
  constructor
  · intro he
    have hq : Complex.exp (kappa * a * displacement a v) =
        Complex.exp (kappa * a * displacement a w) :=
      congrArg (fun t => Complex.exp (kappa * a * t)) he
    rw [exp_displacement hi hv,exp_displacement hi hw] at hq
    obtain ⟨hco,hn⟩ := quadratic_cofactor quadratic_slope linear_secant a
    have inj := quotient_inj hi hco hn (fun hs hx hy hh => mobius_inj hs hn hx hy hh)
    exact (deck hi.nonzero (fixed_location hi).1 hv.1 hw.1).mp (inj hv.2 hw.2 hq)
  · rintro ⟨n,rfl⟩
    exact (displacement_period hi.nonzero w n).1

theorem half_oscillation (hi : Input Qzero a)
    (hv : halfShift a w ∈ liftDomain Qzero a) (hw : w ∈ liftDomain Qzero a) :
    0 < ‖displacement a (halfShift a w) - displacement a w‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => half_not_period hi.nonzero
    ((distinct_displacement hi hv hw).mp he)))

end LeanLibrary.QuadraticDisplacement
