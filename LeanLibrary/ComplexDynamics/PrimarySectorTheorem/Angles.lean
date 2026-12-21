module

public import LeanLibrary.ComplexDynamics.PrimarySectorTheorem.Defs

public section

namespace LeanLibrary.PrimarySectorTheorem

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

theorem edge_angles {p i : ℕ} (hp : 1 < p) (hi : i < p) (rev : Bool) :
    ∃ a b : ℝ, a < b ∧ b < a+1 ∧ direction a = startEdge p rev i ∧
      direction b = endEdge p rev i := by
  -- BEGIN PROOF
  let a := (2 : ℝ)^i * firstAngle p
  let b := (2 : ℝ)^(i + 1) * firstAngle p
  have ha : 0 < a ∧ a < 1 := signed_interval hp i hi
  have hb : b = 2 * a := by
    dsimp [a, b]
    rw [pow_succ]
    ring
  cases rev
  · exact ⟨a, b, by linarith [ha.1], by linarith [ha.2], rfl, rfl⟩
  · refine ⟨-b, -a, by linarith [ha.1], by linarith [ha.2], ?_, ?_⟩
    · simp [startEdge, edgeAt, startAngle, b]
    · simp [endEdge, edgeAt, startAngle, a]
  -- END PROOF

end LeanLibrary.PrimarySectorTheorem
