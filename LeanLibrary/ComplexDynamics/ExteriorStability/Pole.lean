module

public import LeanLibrary.ComplexDynamics.ExteriorStability.Defs

public section

namespace LeanLibrary.ExteriorStability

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
open LeanLibrary.BottcherUniqueness

theorem moving_pole {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ}
    (hf : Tendsto (fun n => F n (a n)) atTop (𝓝 (g z)))
    (ha : Tendsto a atTop (𝓝 z)) (hz : z ∈ puncturedBall) :
    Tendsto (fun n => externalPoint (F n) (a n)) atTop (𝓝 (externalPoint g z)) := by
  -- BEGIN PROOF
  exact hf.div ha (fun hzero ↦ hz.2 (mem_singleton_iff.mpr hzero))
  -- END PROOF

end LeanLibrary.ExteriorStability
