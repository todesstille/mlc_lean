module

public import LeanLibrary.ComplexDynamics.PhaseSeparation.Cycle
public import LeanLibrary.ComplexDynamics.PhaseSeparation.Tip
public import LeanLibrary.ComplexDynamics.PhaseSeparation.Away
public import LeanLibrary.ComplexDynamics.PhaseSeparation.Transfer
public import LeanLibrary.ComplexDynamics.PhaseSeparation.Invariant
public import LeanLibrary.ComplexDynamics.PhaseSeparation.Mirror

public section
noncomputable section

namespace LeanLibrary.PhaseSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree
open LeanLibrary.ProperComponent
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing
open LeanLibrary.PrimaryFourRays
open LeanLibrary.TrappedReturn
open LeanLibrary.ClosedReturnMap
open LeanLibrary.ClosedPullback
open LeanLibrary.ExternalPotential
open LeanLibrary.ConnectedSublevel
open LeanLibrary.SectorTruncation
open LeanLibrary.DecreasingContinua
open LeanLibrary.ReturnHeights
open LeanLibrary.ReturnIntersection
open LeanLibrary.FiniteBoundary
open LeanLibrary.FullTrappedSet
open LeanLibrary.FullCompactLog
open LeanLibrary.CriticalConnectivity
open LeanLibrary.ReturnConnectivity
open LeanLibrary.CompactUnivalence
open LeanLibrary.PhaseNeighborhoods
open LeanLibrary.SatellitePhases

variable {p : ℕ} {rev : Bool} {H U D : Set ℂ} {c y z : ℂ}

theorem phase_period (hp : 1 < p) (k : PrimaryReturn p rev c U y) :
    phaseImage c (trapped c p U) p = trapped c p U := by
  have he := trapped_onto k
  rw [show p-1+1 = p by omega] at he
  exact he

theorem one_sector_exclusion (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) (k : PrimaryReturn p rev c U y)
    (ho : IsOpen D) (hs : IsPreconnected D) (hm : missesEdges p rev c D)
    (hz : z ∈ D) (hw : quadraticMap c z ∈ D) :
    z ∉ cycleUnion c p (trapped c p U) := by
  rintro ⟨i,hi,ha⟩
  have hn := misses_tip hp h hc ho hm
  have hf := primary_cycle hp h hc
  obtain ⟨j,hj,hij,hb⟩ := advance_phase hp hi (phase_period hp k) ha
  have he := primary_phases_closed hp h hc k
  have ht := phase_localization (hf.data i hi) (hf.widths i hi) hs
    (misses_pair hp h hc hm hn hi) hz (he i hi ha)
  have heq := filled_distinct_phases hf.toSectorFan hi hj hij
    (phase_filled _ _ _ _ hb) (subset_closure (ht hw)) (he j hj hb)
  exact hn (heq ▸ hw)

theorem three_point_exclusion (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) (k : PrimaryReturn p rev c U y)
    (ho : IsOpen D) (hs : IsPreconnected D) (hm : missesEdges p rev c D)
    (hz : z ∈ D) (hw : quadraticMap c z ∈ D) (ht : quadraticMap c (quadraticMap c z) ∈ D) :
    z ∉ cycleUnion c p (trapped c p U) ∧ -z ∉ cycleUnion c p (trapped c p U) := by
  have he := phase_period hp k
  have hi := union_forward (K := trapped c p U) (p := p) (c := c) (fun _ hl _ => advance_phase hp hl he)
  exact ⟨one_sector_exclusion hp h hc k ho hs hm hz hw,
    mirror_exclusion hi (one_sector_exclusion hp h hc k ho hs hm hw ht)⟩

end LeanLibrary.PhaseSeparation
