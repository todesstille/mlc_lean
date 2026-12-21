module

public import LeanLibrary.ComplexDynamics.CriticalPhase.Defs

public section

namespace LeanLibrary.CriticalPhase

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

theorem quadratic_first_degree {c : ℂ} {V : Set ℂ} (h : FullDomain V) (hc : c ∈ V) :
    DegreeTwoOn (quadraticMap c) ((quadraticMap c) ⁻¹' V) V c := by
  -- BEGIN PROOF
  have ho := h.opened.preimage (differentiable_quadraticMap c).continuous
  have hh : ConformalOn ((quadraticMap c)^[0]) ((quadraticMap c) ⁻¹' V)
      ((quadraticMap c) ⁻¹' V) := by
    simpa only [iterate_zero] using identity_conformal ho
  simpa only [Nat.zero_add, iterate_one] using iterate_degree hh h.opened h.connected hc
  -- END PROOF

end LeanLibrary.CriticalPhase
