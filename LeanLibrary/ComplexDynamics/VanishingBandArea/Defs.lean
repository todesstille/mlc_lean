module

public import LeanLibrary.ComplexDynamics.OuterBands.Result
public import TauCeti.Analysis.Complex.Conformal.ShortCrosscut
public import TauCeti.Topology.Circle.Metric

@[expose] public section
noncomputable section

namespace LeanLibrary.VanishingBandArea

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

def thinRadius (r : ℝ) (n : ℕ) := 1 - (1-r) / ((n : ℝ)+1)

def bandImage (K : Set ℂ) (f : ℂ → ℂ) (r : ℝ) (n : ℕ) :=
  outerPoint K f '' outerBand (thinRadius r n)

end LeanLibrary.VanishingBandArea
