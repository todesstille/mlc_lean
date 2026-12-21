module

public import LeanLibrary.ComplexDynamics.OuterCoordinates.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.OuterBands

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates

def outerBand (r : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1}

end LeanLibrary.OuterBands
