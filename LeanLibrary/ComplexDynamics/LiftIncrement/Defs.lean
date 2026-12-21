module

public import LeanLibrary.ComplexDynamics.FixedPointFactor.Result

@[expose] public section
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

structure Input (h : ℂ → ℂ) (a : ℂ) : Prop where
  base : h ∈ baseClass
  nonzero : a ≠ 0
  small : ‖a‖ ≤ 1/100
  window_mem : turn a ∈ window
  lower : ‖a‖ ≤ 60 * ‖fixedPt h a‖
  upper : ‖fixedPt h a‖ ≤ 60 * ‖a‖

def quotient (h : ℂ → ℂ) (a z : ℂ) :=
  1 - fixedPt h a * cofactor h (turn a) z / (1 + z * cofactor h (turn a) z)

def increment (h : ℂ → ℂ) (a z : ℂ) :=
  Complex.log (quotient h a z) / (kappa * a)

def liftMap (h : ℂ → ℂ) (a w : ℂ) :=
  w + increment h a (tau a (fixedPt h a) w)

end LeanLibrary.LiftIncrement
