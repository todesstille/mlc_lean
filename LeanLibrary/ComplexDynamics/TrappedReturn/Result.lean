module

public import LeanLibrary.ComplexDynamics.TrappedReturn.Closed
public import LeanLibrary.ComplexDynamics.TrappedReturn.Inside
public import LeanLibrary.ComplexDynamics.TrappedReturn.Invariant
public import LeanLibrary.ComplexDynamics.TrappedReturn.Shift
public import LeanLibrary.ComplexDynamics.TrappedReturn.Tips
public import LeanLibrary.ComplexDynamics.TrappedReturn.Intersection

public section
noncomputable section

namespace LeanLibrary.TrappedReturn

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

variable {g : ℂ → ℂ} {c x y z : ℂ} {a b : ℝ} {m p : ℕ} {U : Set ℂ}

theorem trapped_shift :
    z ∈ trapped c p U ↔ z ∈ closure U ∧ (quadraticMap c)^[p] z ∈ trapped c p U :=
  trapped_iff (filled_iter_iff c z p)

theorem trapped_boundary (h : CharacteristicGap c g x a b m)
    (k : FourRayReturn c g x a b m U y) :
    frontier U ∩ trapped c (m+1) U = {x,y} := by
  have he := filled_tips h k
  have hx : x ∈ frontier U ∩ filled c := by rw [he]; simp
  have hy : y ∈ frontier U ∩ filled c := by rw [he]; simp
  have ht : (quadraticMap c)^[m+1] x = x := by
    rw [Function.iterate_succ_apply']
    exact return_tip h
  have hv := trapped_vertices hx.1.1 hy.1.1 hx.2 hy.2 ht k.preimage
  exact trapped_intersection he hv.1 hv.2

end LeanLibrary.TrappedReturn
