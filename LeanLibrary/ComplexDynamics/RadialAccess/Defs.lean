module

public import LeanLibrary.ComplexDynamics.RadialProbe.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RadialAccess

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
open LeanLibrary.RadialProbe

def RadialLimit (E : ℂ → ℂ) (u y : ℂ) : Prop :=
  Tendsto (fun t : ℝ => E (radialIn u t)) (𝓝[>] 0) (𝓝 y)

def OuterApproach (E : ℂ → ℂ) (u y : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Set ℂ, IsPreconnected A ∧ A ⊆ unitBall ∧
    u ∈ closure A ∧ MapsTo E A (ball y ε)

end LeanLibrary.RadialAccess
