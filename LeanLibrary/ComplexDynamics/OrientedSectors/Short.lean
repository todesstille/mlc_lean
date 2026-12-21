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

theorem small_sector_test {a d : ℝ} (hd : d < 1/2) (hs : |a| < Real.pi)
    (he : a = 2*Real.pi*d ∨ a = 2*Real.pi*d - 2*Real.pi) :
    a = 2*Real.pi*d := by
  -- BEGIN PROOF
  rcases he with he | he
  · exact he
  · have hb := mul_lt_mul_of_pos_left hd Real.two_pi_pos
    linarith [(abs_lt.mp hs).1]
  -- END PROOF

end LeanLibrary.OrientedSectors
