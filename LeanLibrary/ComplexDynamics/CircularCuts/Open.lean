module

public import LeanLibrary.ComplexDynamics.CircularCuts.Defs

public section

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

theorem open_band (r : ℝ) : IsOpen (outerBand r) := by
  -- BEGIN PROOF
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  -- END PROOF

end LeanLibrary.CircularCuts
