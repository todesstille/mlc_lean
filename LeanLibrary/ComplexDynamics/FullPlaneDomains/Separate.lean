module

public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Defs

public section

namespace LeanLibrary.FullPlaneDomains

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
open LeanLibrary.StrictCollar
open LeanLibrary.FilledCollar
open LeanLibrary.ParameterRayCuts

theorem avoid_component {D : Set ℂ} {x y : ℂ} (ho : IsOpen D)
    (hn : y ∉ connectedComponentIn D x) :
    closure (connectedComponentIn D y) ⊆ (connectedComponentIn D x)ᶜ := by
  -- BEGIN PROOF
  apply closure_minimal _ ho.connectedComponentIn.isClosed_compl
  intro z hz hzx
  have hy : y ∈ D := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
  have he := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzx).symm
  exact hn (he ▸ mem_connectedComponentIn hy)
  -- END PROOF

end LeanLibrary.FullPlaneDomains
