module

public import LeanLibrary.ComplexDynamics.CriticalPhase.Restriction
public import LeanLibrary.ComplexDynamics.CriticalPhase.Full
public import LeanLibrary.ComplexDynamics.CriticalPhase.Strict
public import LeanLibrary.ComplexDynamics.CriticalPhase.First
public import LeanLibrary.ComplexDynamics.CriticalPhase.Rotate
public import LeanLibrary.ComplexDynamics.CriticalPhase.Stays

public section
noncomputable section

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

theorem critical_phase {c : ℂ} {m : ℕ} {D V : Set ℂ}
    (h : BufferedMap c (m+1) D V) (hc : c ∈ D)
    (k : ConformalOn ((quadraticMap c)^[m]) D ((quadraticMap c) ⁻¹' V)) :
    QuadraticLike ((quadraticMap c)^[m+1]) ((quadraticMap c) ⁻¹' D) ((quadraticMap c) ⁻¹' V) := by
  have hf : Continuous (quadraticMap c) := by simpa using (iterate_proper c 1).continuous
  exact degree_quadratic_like (rotated_degree (quadratic_first_degree h.source hc) k)
    (full_quadratic_pull h.source hc) (full_quadratic_pull h.target h.degree.value)
    (strict_preimage hf h.strict)

end LeanLibrary.CriticalPhase
