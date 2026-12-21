module

public import LeanLibrary.ComplexDynamics.OutwardCaps.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RadialProbe

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps

def CutNear (E : ℂ → ℂ) (u y : ℂ) (ε δ : ℝ) : Prop :=
  ∃ v b, OuterCap v b ∧ u ∈ ball v b ∧ closedBall v b ⊆ ball u δ ∧
    MapsTo E (capArc v b) (ball y ε)

end LeanLibrary.RadialProbe
