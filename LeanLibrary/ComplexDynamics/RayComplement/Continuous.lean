module

public import LeanLibrary.ComplexDynamics.RayComplement.Defs

public section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

theorem difference_path {g : ℂ → ℂ} {c u x : ℂ} (h : RayEnd c g u x) (y : ℂ) :
    Continuous (rayDifference g u x y) ∧ rayDifference g u x y 0 = 1 := by
  -- BEGIN PROOF
  obtain ⟨hzero, _, hc⟩ := radius_ends u
  refine ⟨(numerator_path h).sub (hc.mul continuous_const), ?_⟩
  rw [rayDifference, (numerator_values h).1, hzero, zero_mul, sub_zero]
  -- END PROOF

end LeanLibrary.RayComplement
