module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Result

@[expose] public section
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

def liftDomain (h : ℂ → ℂ) (a : ℂ) :=
  regularSet a ∩ (tau a (fixedPt h a)) ⁻¹' localDisk

structure IsLift (h : ℂ → ℂ) (a : ℂ) (D : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (liftMap h a) D
  injective : InjOn (liftMap h a) D
  inputs : D ⊆ regularSet a
  outputs : MapsTo (liftMap h a) D (regularSet a)
  equation : ∀ w ∈ D, tau a (fixedPt h a) (liftMap h a w) =
    twist h (turn a) (tau a (fixedPt h a) w)
  periodic : ∀ w : ℂ, liftMap h a (w + a⁻¹) = liftMap h a w + a⁻¹

end LeanLibrary.CylinderLift
