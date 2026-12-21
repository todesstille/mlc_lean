module

public import LeanLibrary.ComplexDynamics.SectorProbe.Defs

public section

namespace LeanLibrary.SectorProbe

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

theorem polar_direction {w : ℂ} (hw : ‖w‖ = 1) : ∃ a : ℝ, direction a = w := by
  -- BEGIN PROOF
  refine ⟨-w.arg / (2 * Real.pi), ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : -(((-w.arg / (2 * Real.pi)) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
      (w.arg : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [direction, he]
  simpa only [hw, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w
  -- END PROOF

end LeanLibrary.SectorProbe
