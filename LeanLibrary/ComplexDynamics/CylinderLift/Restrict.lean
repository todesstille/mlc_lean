module

public import LeanLibrary.ComplexDynamics.CylinderLift.Defs

public section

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

theorem restrict_lift {h : ℂ → ℂ} {a : ℂ} {D E : Set ℂ} (hi : IsLift h a D) (hs : E ⊆ D) :
    IsLift h a E := by
  -- BEGIN PROOF
  exact ⟨hi.analytic.mono hs, hi.injective.mono hs, hs.trans hi.inputs,
    fun _ hw => hi.outputs (hs hw), fun w hw => hi.equation w (hs hw), hi.periodic⟩
  -- END PROOF

end LeanLibrary.CylinderLift
