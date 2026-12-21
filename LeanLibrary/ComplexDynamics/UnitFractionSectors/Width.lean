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

theorem edge_width {p i : ℕ} (hp : 1 < p) (hi : i < p) (rev : Bool) :
    angularWidth (startEdge p rev i) (endEdge p rev i) (sectorWidth p i) := by
  -- BEGIN PROOF
  have hd : 0 < sectorWidth p i ∧ sectorWidth p i < 1 := signed_interval hp i hi
  have hn : sectorWidth p (i + 1) = 2 * sectorWidth p i := by
    simp only [sectorWidth, pow_succ]
    ring
  cases rev
  · change angularWidth (direction (sectorWidth p i)) (direction (sectorWidth p (i + 1)))
      (sectorWidth p i)
    rw [hn]
    have hw := direction_width (a := sectorWidth p i) (b := 2 * sectorWidth p i)
      (by linarith [hd.1]) (by linarith [hd.2])
    rwa [show 2 * sectorWidth p i - sectorWidth p i = sectorWidth p i by ring] at hw
  · change angularWidth (direction ((2 : ℝ) ^ (i + 1) * -firstAngle p))
      (direction ((2 : ℝ) ^ i * -firstAngle p)) (sectorWidth p i)
    rw [mul_neg, mul_neg, ← sectorWidth, ← sectorWidth, hn]
    have hw := direction_width (a := -(2 * sectorWidth p i)) (b := -sectorWidth p i)
      (by linarith [hd.1]) (by linarith [hd.2])
    rwa [show -sectorWidth p i - -(2 * sectorWidth p i) = sectorWidth p i by ring] at hw
  -- END PROOF

end LeanLibrary.UnitFractionSectors
