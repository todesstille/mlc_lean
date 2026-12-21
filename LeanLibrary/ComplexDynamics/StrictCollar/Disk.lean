module

public import LeanLibrary.ComplexDynamics.StrictCollar.Defs

public section

namespace LeanLibrary.StrictCollar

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
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage
open LeanLibrary.UnivalentCollar
open LeanLibrary.OrbitCut
open LeanLibrary.RepellingDisk
open LeanLibrary.SheetNeighborhood
open LeanLibrary.SheetTarget

theorem disk_pull {f : ℂ → ℂ} {S : Set ℂ} {z x : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hs : ∃ r, ExpandingDisk f x r ∧ z ∈ S ∪ ball x r)
    (hf : f z ∈ closedBall x δ) : z ∈ S ∪ ball x δ := by
  -- BEGIN PROOF
  obtain ⟨r, hr, hz | hz⟩ := hs
  · exact Or.inl hz
  · exact Or.inr (shrinks_to_center hr hz hd hf)
  -- END PROOF

end LeanLibrary.StrictCollar
