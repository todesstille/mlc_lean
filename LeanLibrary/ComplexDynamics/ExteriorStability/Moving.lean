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

theorem family_moving {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    {a : ℕ → ℂ} {z : ℂ} (hf : SeriesLimit F s f) (ha : Tendsto a atTop (𝓝 z)) (hz : z ∈ unitBall) :
    Tendsto (fun n => F (s n) (a (s n))) atTop (𝓝 (f z)) := by
  -- BEGIN PROOF
  have ho : IsOpen unitBall := isOpen_ball
  apply hf.limit.tendsto_comp (hf.analytic.continuousOn z hz) hz
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)]
  exact ha.comp hf.increasing.tendsto_atTop
  -- END PROOF

end LeanLibrary.ExteriorStability
