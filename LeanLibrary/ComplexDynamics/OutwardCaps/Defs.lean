module

public import LeanLibrary.ComplexDynamics.RadialOscillation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.OutwardCaps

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

def capCenter (u : ℂ) (t : ℝ) := ((1+t : ℝ) : ℂ) * u

structure OuterCap (v : ℂ) (b : ℝ) : Prop where
  positive : 0 < b
  strict : 1 + b^2 < ‖v‖^2

end LeanLibrary.OutwardCaps
