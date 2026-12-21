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

theorem difference_period {f : ℂ → ℂ} {x z : ℂ} {n i j : ℕ} (hij : i < j) (hj : j < n)
    (hi' : f^[n-i] z = x) (hj' : f^[n-j] z = x) : f^[j-i] x = x := by
  -- BEGIN PROOF
  have hidx : n-i = (j-i)+(n-j) := by omega
  rw [hidx, Function.iterate_add_apply, hj'] at hi'
  exact hi'
  -- END PROOF

end LeanLibrary.PhaseCoincidence
