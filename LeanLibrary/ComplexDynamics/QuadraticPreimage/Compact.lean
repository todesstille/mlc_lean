module

public import LeanLibrary.ComplexDynamics.QuadraticPreimage.Defs

public section

namespace LeanLibrary.QuadraticPreimage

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

theorem quadratic_proper (c : ℂ) {K : Set ℂ} (hk : IsCompact K) : IsCompact ((quadraticMap c) ⁻¹' K) := by
  -- BEGIN PROOF
  obtain ⟨R, hR, hbound⟩ := hk.isBounded.exists_pos_norm_le
  have hc : Continuous (quadraticMap c) := (differentiable_quadraticMap c).continuous
  refine (isCompact_closedBall (0 : ℂ) (R + ‖c‖ + 1)).of_isClosed_subset
    (hk.isClosed.preimage hc) ?_
  intro z hz
  have hz' := hbound (quadraticMap c z) hz
  have hsq : ‖z‖^2 ≤ R + ‖c‖ := calc
    ‖z‖^2 = ‖quadraticMap c z - c‖ := by rw [← norm_pow, quadraticMap_def, add_sub_cancel_right]
    _ ≤ ‖quadraticMap c z‖ + ‖c‖ := norm_sub_le _ _
    _ ≤ R + ‖c‖ := add_le_add hz' le_rfl
  apply mem_closedBall_zero_iff.mpr
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg c]
  -- END PROOF

end LeanLibrary.QuadraticPreimage
