module

public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Defs

public section

namespace LeanLibrary.SmallSectorOpposite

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

theorem two_large_impossible {a b d : ℝ} (hd : d < 1/2) (ha : a = 2*Real.pi*d - 2*Real.pi)
    (hb : b = 2*Real.pi*d - 2*Real.pi) (hs : |a+b| < 2*Real.pi) : False := by
  -- BEGIN PROOF
  have hscale := mul_lt_mul_of_pos_left hd Real.pi_pos
  linarith [(abs_lt.mp hs).1]
  -- END PROOF

end LeanLibrary.SmallSectorOpposite
