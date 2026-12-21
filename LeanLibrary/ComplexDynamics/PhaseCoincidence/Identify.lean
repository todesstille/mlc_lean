module

public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Defs

public section

namespace LeanLibrary.PhaseCoincidence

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
open LeanLibrary.FullPlaneDomains
open LeanLibrary.FullTrappedSet LeanLibrary.ProperComponent
open LeanLibrary.FullPreimages
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnConnectivity LeanLibrary.FullPlaneDomains
open LeanLibrary.BufferedReturn
open LeanLibrary.ReturnFilledSet
open LeanLibrary.PolynomialLikeReturn
open LeanLibrary.ConformalTarget
open LeanLibrary.CriticalPhase
open LeanLibrary.ClosedPullback
open LeanLibrary.CriticalRenormalization
open LeanLibrary.CharacteristicBoundary LeanLibrary.ReturnPieces LeanLibrary.AngularWindows LeanLibrary.WindowSide LeanLibrary.WindowPullback
open LeanLibrary.IntermediateImages

theorem common_is_vertex {c x : ℂ} {X : Set ℂ} {n i j : ℕ} {z : ℂ}
    (h : PhaseCycle c X n x) (hij : i < j) (hj : j < n)
    (hz : z ∈ phase c X i) (ht : (quadraticMap c)^[n-j] z = x)
    (hx : (quadraticMap c)^[j-i] x = x) : z = (quadraticMap c)^[i] x := by
  -- BEGIN PROOF
  obtain ⟨v, hv, rfl⟩ := hz
  have hn : n - j + i < n := by omega
  have he : (quadraticMap c)^[n - j + i] v = x := by rwa [iterate_add_apply]
  have hx' : (quadraticMap c)^[n - j + i] x = x := by
    have hh := h.fixed
    rw [show n = (n - j + i) + (j - i) by omega, iterate_add_apply, hx] at hh
    exact hh
  rw [h.simple _ hn hv h.vertex (he.trans hx'.symm)]
  -- END PROOF

end LeanLibrary.PhaseCoincidence
