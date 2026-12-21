module

public import LeanLibrary.ComplexDynamics.CompactRayArc.Defs

public section

namespace LeanLibrary.CompactRayArc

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

theorem arc_separation {u c x : ℂ} {S : Set ℝ} (hu : ‖u‖ = 1) (hc : c ∈ mandelbrotSet)
    (hx : x ∈ filled c) (hs : IsCompact S) (hp : S ⊆ Ioi 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ S, r < dist (dynRay (seriesAt c) u t) x := by
  -- BEGIN PROOF
  by_cases hn : S.Nonempty
  · have h := (chosen_chart hc).toExternalSeries
    have hd : ContinuousOn (fun t => dist (dynRay (seriesAt c) u t) x) S :=
      (continuous_id.dist (continuous_const : Continuous (fun _ : ℂ => x))).comp_continuousOn
        ((ray_data h hu).1.mono hp)
    obtain ⟨t₀, ht₀, hmin⟩ := hs.exists_isMinOn hn hd
    have hout : dynRay (seriesAt c) u t₀ ∈ outside c :=
      external_maps h (ray_arg hu (hp ht₀)).1
    have hne : dynRay (seriesAt c) u t₀ ≠ x := by
      intro he
      rw [he] at hout
      exact (outside_iff.mp hout) hx
    have hpos := dist_pos.mpr hne
    refine ⟨dist (dynRay (seriesAt c) u t₀) x / 2, half_pos hpos, ?_⟩
    exact fun _ ht => (half_lt_self hpos).trans_le (hmin ht)
  · exact ⟨1, zero_lt_one, fun t ht => (hn ⟨t, ht⟩).elim⟩
  -- END PROOF

end LeanLibrary.CompactRayArc
