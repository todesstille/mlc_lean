module

public import LeanLibrary.ComplexDynamics.OrientedSectors.Defs

public section

namespace LeanLibrary.OrientedSectors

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

theorem large_sector_test {a d : ℝ} (hd : 1/2 < d) (hs : |a| < Real.pi)
    (he : a = 2*Real.pi*d ∨ a = 2*Real.pi*d - 2*Real.pi) :
    a = 2*Real.pi*d - 2*Real.pi := by
  -- BEGIN PROOF
  refine he.resolve_left fun heq => ?_
  have hlt := mul_lt_mul_of_pos_left hd (show 0 < 2 * Real.pi by positivity)
  have hau := (abs_lt.mp hs).2
  linarith
  -- END PROOF

end LeanLibrary.OrientedSectors
