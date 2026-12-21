module

public import LeanLibrary.ComplexDynamics.UnitFractionSectors.Defs

public section

namespace LeanLibrary.UnitFractionSectors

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

theorem edge_period {p : ℕ} (hp : 1 < p) (rev : Bool) :
    edgeAt p rev p = edgeAt p rev 0 := by
  -- BEGIN PROOF
  have hpow : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
  have hangle : (2 : ℝ) ^ p * firstAngle p = firstAngle p + 1 := by
    unfold firstAngle
    field_simp [ne_of_gt (sub_pos.mpr hpow)]
    ring
  cases rev
  · simp only [edgeAt, startAngle, Bool.false_eq_true, ite_false, pow_zero, one_mul, hangle]
    simpa only [Int.cast_one] using direction_periodic (firstAngle p) 1
  · simp only [edgeAt, startAngle, ite_true, pow_zero, one_mul, mul_neg, hangle]
    have hshift : -(firstAngle p + 1) = -firstAngle p + ((-1 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hshift]
    exact direction_periodic (-firstAngle p) (-1)
  -- END PROOF

end LeanLibrary.UnitFractionSectors
