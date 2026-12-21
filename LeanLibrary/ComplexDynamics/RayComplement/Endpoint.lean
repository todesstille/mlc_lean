module

public import LeanLibrary.ComplexDynamics.RayComplement.Defs

public section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

theorem off_endpoint {g : ℂ → ℂ} {c u x y : ℂ} (h : RayEnd c g u x) (hy : y ∈ offRay g u x)
    (z : ℂ) : x ≠ y ∧
    rayDifference g u x z 1 / rayDifference g u x y 1 = (x-z)/(x-y) := by
  -- BEGIN PROOF
  have hn := hy 1
  rw [ray_difference_end h y] at hn
  refine ⟨sub_ne_zero.mp (right_ne_zero_of_mul hn), ?_⟩
  rw [ray_difference_end h z, ray_difference_end h y]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hn)
  -- END PROOF

end LeanLibrary.RayComplement
