module

public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.DenseLanding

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

def approachLens (a y : ℂ) (n : ℕ) :=
  ball a (dist y a) ∩ ball y (1/((n : ℝ)+1))

end LeanLibrary.DenseLanding
