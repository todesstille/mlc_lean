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

theorem width_wide {p : ℕ} (hp : 1 < p) : 1/2 < sectorWidth p (p-1) := by
  -- BEGIN PROOF
  have hp0 : p ≠ 0 := by omega
  have hpow : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) hp0
  have hstep : p - 1 + 1 = p := by omega
  have hlast : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
    calc
      (2 : ℝ) ^ p = 2 ^ (p - 1 + 1) := by rw [hstep]
      _ = 2 ^ (p - 1) * 2 := pow_succ _ _
  rw [sectorWidth, firstAngle, mul_one_div]
  apply (lt_div_iff₀ (sub_pos.mpr hpow)).mpr
  linarith
  -- END PROOF

end LeanLibrary.UnitFractionSectors
