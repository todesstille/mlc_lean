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

theorem probe_injective {D : ℝ} (hr : 0 < radiusRatio D) : Injective (probeMap D) := by
  -- BEGIN PROOF
  intro x y he
  have hn : (radiusRatio D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he' : (1 - (radiusRatio D : ℂ) * x)⁻¹ = (1 - (radiusRatio D : ℂ) * y)⁻¹ := he
  exact mul_left_cancel₀ hn (sub_right_inj.mp (inv_inj.mp he'))
  -- END PROOF

end LeanLibrary.RayTestDisk
