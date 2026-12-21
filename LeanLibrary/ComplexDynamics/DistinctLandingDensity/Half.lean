module

public import LeanLibrary.ComplexDynamics.DistinctLandingDensity.Defs

public section

namespace LeanLibrary.DistinctLandingDensity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.RayAccumulation LeanLibrary.PrimaryRayPeriod

theorem half_turn (t : ℝ) : direction (t+1/2) = -direction t := by
  -- BEGIN PROOF
  have he : -((t + 1 / 2 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
      -(t : ℂ) * (2 * Real.pi * Complex.I) - (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [direction, direction, he, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg_eq_neg_div, div_one]
  -- END PROOF

end LeanLibrary.DistinctLandingDensity
