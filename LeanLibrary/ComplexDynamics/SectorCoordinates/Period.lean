module

public import LeanLibrary.ComplexDynamics.SectorCoordinates.Defs

public section

namespace LeanLibrary.SectorCoordinates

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

theorem lift_angle (t a : ℝ) : ∃ q ∈ Ico a (a+1), direction q = direction t := by
  -- BEGIN PROOF
  have hlo := Int.floor_le (t - a)
  have hhi := Int.lt_floor_add_one (t - a)
  refine ⟨t - (⌊t - a⌋ : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
  simpa only [Int.cast_neg, sub_eq_add_neg] using direction_periodic t (-⌊t - a⌋)
  -- END PROOF

end LeanLibrary.SectorCoordinates
