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

theorem same_limit_constant {c x y b : ℂ} {g : ℂ → ℂ} {a : ℕ → ℂ} (h : ExternalSeries c g)
    (ha : Approach a) (hb : b ∈ rightPlane)
    (hx : Tendsto (fun k => externalPoint g (a k)) atTop (𝓝 x))
    (hy : Tendsto (fun k => rescale g (a k) b) atTop (𝓝 y)) : x = y := by
  -- BEGIN PROOF
  exact LeanLibrary.ExternalLimits.limits_with_shift h ha hb tendsto_const_nhds hx hy
  -- END PROOF

end LeanLibrary.RayAccumulation
