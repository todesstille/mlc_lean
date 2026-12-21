module

public import LeanLibrary.ComplexDynamics.LiftBounds.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParameterIncrement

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

def circleR : ℝ := radius/8
def paramLog (h : ℂ → ℂ) (z a : ℂ) := Complex.log (quotient h a z)
def continued (h : ℂ → ℂ) (z a : ℂ) := dslope (paramLog h z) 0 a / kappa

structure ParamRange (r : ℝ) : Prop extends SmallAngles r where
  separation : 60 * r < circleR

end LeanLibrary.ParameterIncrement
