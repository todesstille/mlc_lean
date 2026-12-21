module

public import LeanLibrary.ComplexDynamics.ConnectedSublevel.Choose
public import LeanLibrary.ComplexDynamics.ConnectedSublevel.Extend
public import LeanLibrary.ComplexDynamics.ConnectedSublevel.Low
public import LeanLibrary.ComplexDynamics.ConnectedSublevel.Escape
public import LeanLibrary.ComplexDynamics.ConnectedSublevel.Compact

public section
noncomputable section

namespace LeanLibrary.ConnectedSublevel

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

variable {g : ℂ → ℂ} {c : ℂ} {S : Set ℂ} {f : ℂ → ℝ} {t : ℝ}

theorem connected_low (hs : IsPreconnected S) (hf : Continuous f)
    (ht : IsConnected (levelPart S f t)) :
    IsConnected (lowPart S f t) := by
  refine ⟨low_nonempty ht.nonempty,isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro A B ha hb hi hd
  rcases level_side ht.isPreconnected ha hb hi hd with he | he
  · exact extend_cover hs hf ha hb hi hd he
  · rw [union_comm] at hi
    rw [inter_comm A B] at hd
    exact (extend_cover hs hf hb ha hi hd he).symm

theorem compact_low (h : ExteriorChart c g) (hs : IsClosed S) :
    IsCompact (lowPart S (potential c) 1) :=
  compact_truncation hs (fun _ hz => escape_bound h hz)

end LeanLibrary.ConnectedSublevel
