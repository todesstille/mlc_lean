module

public import LeanLibrary.ComplexDynamics.RepellingBarrier.Defs

public section

namespace LeanLibrary.RepellingBarrier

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
open LeanLibrary.RayBarrier

theorem circle_in_punctured {x : ℂ} {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] x, P z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ z ∈ sphere x r, z ≠ x ∧ P z := by
  -- BEGIN PROOF
  have hs : {z | P z} ∈ 𝓝[≠] x := hp
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
  have hm : 0 < min ε δ := lt_min he hδ
  refine ⟨min ε δ / 2, half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _), ?_⟩
  intro z hz
  have hr := mem_sphere.mp hz
  have hn := dist_pos.mp (hr.symm ▸ half_pos hm)
  exact ⟨hn, hsub ⟨mem_ball.mpr (hr.trans_lt ((half_lt_self hm).trans_le (min_le_right _ _))),
    mem_compl_singleton_iff.mpr hn⟩⟩
  -- END PROOF

end LeanLibrary.RepellingBarrier
