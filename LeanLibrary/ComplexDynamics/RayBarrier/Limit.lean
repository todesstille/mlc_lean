module

public import LeanLibrary.ComplexDynamics.RayBarrier.Defs

public section

namespace LeanLibrary.RayBarrier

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
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc

theorem inside_limit {γ : ℝ → ℂ} {x y : ℂ} {r s : ℝ} (hs : 0 < s)
    (hi : ∀ t : ℝ, 0 < t → t ≤ s → γ t ∈ ball x r)
    (hl : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y)) :
    y ∈ closedBall x r := by
  -- BEGIN PROOF
  apply isClosed_closedBall.mem_of_tendsto hl
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨s, hs, ?_⟩
  exact fun t ht => ball_subset_closedBall (hi t ht.1 ht.2.le)
  -- END PROOF

end LeanLibrary.RayBarrier
