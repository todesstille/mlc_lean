module

public import LeanLibrary.ComplexDynamics.ClosedReturnMap.Proper
public import LeanLibrary.ComplexDynamics.ClosedReturnMap.Open
public import LeanLibrary.ComplexDynamics.ClosedReturnMap.Closure
public import LeanLibrary.ComplexDynamics.ClosedReturnMap.Boundary
public import LeanLibrary.ComplexDynamics.ClosedReturnMap.Mark
public import LeanLibrary.ComplexDynamics.ClosedReturnMap.Onto

public section
noncomputable section

namespace LeanLibrary.ClosedReturnMap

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem closed_return_exists (h : CharacteristicGap c g x a b m) :
    ∃ D z, ClosedReturn c g x a b m D z := by
  obtain ⟨D,k,hr⟩ := closed_return h
  exact ⟨D,closed_return_of_piece h k hr⟩

theorem closed_branch_bijective (h : ClosedReturn c g x a b m U y) :
    BijOn ((quadraticMap c)^[m]) (closure U)
      ((quadraticMap c) ⁻¹' closure (characteristicSector g x a b)) := by
  have he := h.piece.branch.bijective
  rw [Nat.sub_zero] at he
  rw [← open_preimage_closure (quadratic_open c) (by unfold quadraticMap; fun_prop)]
  exact proper_closed_image (iterate_proper c m) he h.branch.injective

theorem closed_return_image (h : ClosedReturn c g x a b m U y) :
    ((quadraticMap c)^[m+1]) '' closure U = closure (characteristicSector g x a b) :=
  closed_onto (closed_branch_bijective h)

end LeanLibrary.ClosedReturnMap
