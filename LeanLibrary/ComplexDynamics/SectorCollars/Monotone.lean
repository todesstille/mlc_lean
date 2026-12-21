module

public import LeanLibrary.ComplexDynamics.SectorCollars.Defs

public section

namespace LeanLibrary.SectorCollars

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization

theorem collar_mono {δ η r t : ℝ} (hd : δ ≤ r) (he : η ≤ t) (c x : ℂ) (S : Set ℂ) :
    collar c x S δ η ⊆ collar c x S r t := by
  -- BEGIN PROOF
  rintro z ⟨hz | hz, hh⟩
  · exact ⟨Or.inl hz, le_trans hh he⟩
  · exact ⟨Or.inr (closedBall_subset_closedBall hd hz), le_trans hh he⟩
  -- END PROOF

end LeanLibrary.SectorCollars
