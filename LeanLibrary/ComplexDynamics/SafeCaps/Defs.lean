module

public import LeanLibrary.ComplexDynamics.DenseLanding.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SafeCaps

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
open LeanLibrary.ExteriorApproaches
open LeanLibrary.DenseLanding

def capFamily (E : ℂ → ℂ) (W : Set ℂ) (r : ℝ) : Set (ℂ × ℝ) :=
  {p | OuterCap p.1 p.2 ∧ closedBall p.1 p.2 ⊆ {z | r < ‖z‖} ∧
    MapsTo E (capArc p.1 p.2) W}

def capUnion (T : Set (ℂ × ℝ)) := ⋃ p ∈ T, ball p.1 p.2

end LeanLibrary.SafeCaps
