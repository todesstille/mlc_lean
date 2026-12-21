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

theorem probe_values {D : ℝ} (hd : 2 ≤ D) (hr : 0 < radiusRatio D) :
    probeMap D 0 = 1 ∧ probeMap D (probePoint D) = (D : ℂ) := by
  -- BEGIN PROOF
  have hr' : (radiusRatio D : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · simp [probeMap]
  · unfold probeMap probePoint
    push_cast
    rw [mul_div_cancel₀ _ hr']
    rw [sub_sub_cancel, one_div, inv_inv]
  -- END PROOF

end LeanLibrary.RayTestDisk
