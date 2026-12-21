module

public import LeanLibrary.ComplexDynamics.RadialAccess.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorApproaches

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
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua

structure ShrinkingApproach (K : Set ℂ) (A : ℕ → Set ℂ) (y : ℂ) : Prop where
  target : y ∈ K
  connected : ∀ n, IsConnected (A n)
  outside : ∀ n, A n ⊆ Kᶜ
  nested : Antitone A
  small : ∀ U ∈ 𝓝 y, ∃ n, A n ⊆ U

def approachSet (f : ℂ → ℂ) (A : ℕ → Set ℂ) :=
  ⋂ n, closure (outerCoord f '' A n)

end LeanLibrary.ExteriorApproaches
