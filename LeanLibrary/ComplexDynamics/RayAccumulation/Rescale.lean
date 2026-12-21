module

public import LeanLibrary.ComplexDynamics.RayAccumulation.Defs

public section

namespace LeanLibrary.RayAccumulation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays

theorem compare_radii {u : ℂ} {t : ℝ} {m n : ℕ} (h : squareIter m u = squareIter n u)
    (hd : depth (radiusPoint (squareIter m u) (2^m * t)) = 2^m * t) (g : ℂ → ℂ) :
    rescale g (radiusPoint (squareIter m u) (2^m * t)) (((2 : ℝ)^n / (2 : ℝ)^m : ℝ) : ℂ) =
      dynRay g (squareIter n u) (2^n * t) := by
  -- BEGIN PROOF
  have he : ((2 : ℝ) ^ n / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * t) = (2 : ℝ) ^ n * t := by
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [rescale, rescale_direction hd, he, h]
  rfl
  -- END PROOF

end LeanLibrary.RayAccumulation
