module

public import LeanLibrary.ComplexDynamics.RayPersistence.Defs

public section

namespace LeanLibrary.RayPersistence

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
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn

theorem start_arc {g : ℂ → ℂ} {u x : ℂ} {D r : ℝ} (hd : 1 < D) (hr : 0 < r)
    (hl : Lands g u x) : ∃ s : ℝ, 0 < s ∧ arcInside (dynRay g u) x r s D := by
  -- BEGIN PROOF
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), dynRay g u t ∈ ball x r :=
    hl.eventually (ball_mem_nhds x hr)
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hb
  have hD := zero_lt_one.trans hd
  let s := δ / (2 * D)
  have hs : 0 < s := div_pos hδ (mul_pos (by norm_num) hD)
  have hmul : D * s = δ / 2 := by
    dsimp [s]
    field_simp [hD.ne']
  refine ⟨s, hs, fun _ ht => hsmall ⟨hs.trans_le ht.1, ?_⟩⟩
  exact (ht.2.trans_eq hmul).trans_lt (half_lt_self hδ)
  -- END PROOF

end LeanLibrary.RayPersistence
