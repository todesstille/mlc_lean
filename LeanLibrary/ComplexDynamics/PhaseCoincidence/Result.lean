module

public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Cycle
public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Advance
public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Both
public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Short
public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Identify
public import LeanLibrary.ComplexDynamics.PhaseCoincidence.Same

public section
noncomputable section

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

variable {c x z : ℂ} {X : Set ℂ} {n i j : ℕ}

theorem intersection_returns (h : PhaseCycle c X n x) (hi : i < n) (hj : j < n)
    (hn : i ≠ j) (ha : z ∈ phase c X i) (hb : z ∈ phase c X j) :
    (quadraticMap c)^[n-i] z = x :=
  common_return h hi hj hn (phase_forward_by h.onto hi hj hb) ha

theorem ordered_coincidence (h : PhaseCycle c X n x) (hij : i < j) (hj : j < n)
    (ha : z ∈ phase c X i) (hb : z ∈ phase c X j) :
    z = (quadraticMap c)^[i] x ∧ z = (quadraticMap c)^[j] x := by
  have hi := hij.trans hj
  have ht := intersection_returns h hj hi hij.ne' hb ha
  have he := difference_period hij hj (intersection_returns h hi hj hij.ne ha hb) ht
  have hz := common_is_vertex h hij hj ha ht he
  exact ⟨hz,hz.trans (shifted_vertex hij he)⟩

theorem phase_coincidence (h : PhaseCycle c X n x) (hi : i < n) (hj : j < n)
    (hn : i ≠ j) (ha : z ∈ phase c X i) (hb : z ∈ phase c X j) :
    z = (quadraticMap c)^[i] x ∧ z = (quadraticMap c)^[j] x := by
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ordered_coincidence h hl hj ha hb
  · exact (ordered_coincidence h hl hi hb ha).symm

end LeanLibrary.PhaseCoincidence
