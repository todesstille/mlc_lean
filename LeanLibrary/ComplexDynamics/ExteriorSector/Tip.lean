module

public import LeanLibrary.ComplexDynamics.ExteriorSector.Defs

public section

namespace LeanLibrary.ExteriorSector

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

theorem landing_inside {g : ℂ → ℂ} {c x y : ℂ} {a b t : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < t)
    (hb : t < b) (hu : b < a+1) (l : RayEnd c g (direction t) y) (hn : x ≠ y) :
    separation g (direction a) (direction b) x y < 0 := by
  -- BEGIN PROOF
  rw [(other_endpoint h.left h.right l hn).1, gap_reverse (direction b) (direction t),
    ordered_gap ha (hb.trans hu), ordered_gap hb (by linarith)]
  have hwidth : b - a < 1 := by linarith
  have hscale : 0 < 2 * Real.pi := by positivity
  linarith [mul_lt_mul_of_pos_left hwidth hscale]
  -- END PROOF

end LeanLibrary.ExteriorSector
