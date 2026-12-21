module

public import LeanLibrary.ComplexDynamics.DiskOmission.Defs

public section

namespace LeanLibrary.DiskOmission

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

theorem disk_slope {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f unitBall) (hi : InjOn f unitBall) :
    deriv f 0 ≠ 0 := by
  -- BEGIN PROOF
  have hn : unitBall ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ zero_lt_one
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha 0 (mem_of_mem_nhds hn))).mp
    ⟨unitBall, hn, hi⟩
  -- END PROOF

end LeanLibrary.DiskOmission
