module

public import LeanLibrary.ComplexDynamics.FullTrappedSet.Map
public import LeanLibrary.ComplexDynamics.FullTrappedSet.Step
public import LeanLibrary.ComplexDynamics.FullTrappedSet.Iterate
public import LeanLibrary.ComplexDynamics.FullTrappedSet.Partition
public import LeanLibrary.ComplexDynamics.FullTrappedSet.Connected

public section
noncomputable section

namespace LeanLibrary.FullTrappedSet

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U B : Set ℂ}

theorem enclosed_subset (h : ClosedReturn c g x a b m U y)
    (ho : IsOpen B) (hi : B ⊆ filled c) (hb : frontier B ⊆ trapped c (m+1) U) :
    B ⊆ trapped c (m+1) U := by
  intro z hz
  refine ⟨hi hz,?_⟩
  intro n
  induction n generalizing z B with
  | zero => exact no_exit h ho hi (hb.trans trapped_inside) hz
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have ht := iterate_open c (m+1)
    have he := open_closed_frontier ht (iterate_proper c (m+1)).isClosedMap ho
    apply ih (B := (quadraticMap c)^[m+1] '' B) (z := (quadraticMap c)^[m+1] z)
    all_goals first | exact ht B ho | exact image_inside_filled hi (m+1) |
      exact image_frontier_step hb he | exact mem_image_of_mem _ hz

theorem trapped_full (h : ClosedReturn c g x a b m U y) :
    IsConnected (trapped c (m+1) U)ᶜ := by
  have he : outside c = (filled c)ᶜ := Set.ext (fun _ => outside_iff)
  exact complement_connected (trapped_compact _ _ _).isClosed
    (connected_exterior h.gap.landing.left.chart) he (fun _ hz => hz.1)
    (fun _ ho hi hb => enclosed_subset h ho hi hb)
    (fun _ _ => separated_open (trapped_compact _ _ _).isClosed)

end LeanLibrary.FullTrappedSet
