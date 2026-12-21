module

public import LeanLibrary.ComplexDynamics.RayTestDisk.Defs

public section

namespace LeanLibrary.RayTestDisk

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
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission

theorem power_large {D : ℝ} (hd : 2 ≤ D) {m : ℕ} (hm : 2 ≤ m) : 2*D ≤ D^m := by
  -- BEGIN PROOF
  have hd' : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 2).trans hd
  calc
    2 * D ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hd (zero_le_one.trans hd')
    _ ≤ D ^ m := pow_le_pow_right₀ hd' hm
  -- END PROOF

end LeanLibrary.RayTestDisk
