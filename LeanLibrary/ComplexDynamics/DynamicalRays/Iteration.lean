module

public import LeanLibrary.ComplexDynamics.DynamicalRays.Defs

public section

namespace LeanLibrary.DynamicalRays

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

theorem ray_power (u : ℂ) (t : ℝ) (n : ℕ) :
    squareIter n (radiusPoint u t) = radiusPoint (squareIter n u) (2^n * t) := by
  -- BEGIN PROOF
  unfold radiusPoint squareIter
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, Nat.cast_pow]
  push_cast
  rw [mul_neg]
  -- END PROOF

end LeanLibrary.DynamicalRays
