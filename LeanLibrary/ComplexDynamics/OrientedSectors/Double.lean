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

theorem double_width {u v : ℂ} {d : ℝ} (h : angularWidth u v d) (hd : d < 1/2) :
    angularWidth (u^2) (v^2) (2*d) := by
  -- BEGIN PROOF
  refine ⟨by linarith [h.1], by linarith, ?_⟩
  rw [← div_pow, h.2.2, ← direction_mul]
  congr 1
  norm_num [mul_neg]
  -- END PROOF

end LeanLibrary.OrientedSectors
