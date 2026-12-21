module

public import LeanLibrary.ComplexDynamics.VanishingBandArea.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CircularCuts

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

def capArc (u : ℂ) (t : ℝ) : Set ℂ := unitBall ∩ sphere u t

def radialIn (u : ℂ) (t : ℝ) := ((1-t : ℝ) : ℂ) * u

end LeanLibrary.CircularCuts
