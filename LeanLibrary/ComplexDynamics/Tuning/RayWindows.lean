module

public import LeanLibrary.ComplexDynamics.Tuning.ReturnDigits

/-! Dynamic angle tests for a marked return with a repelling vertex. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.HyperbolicComponents LeanLibrary.ParabolicRoots
open LeanLibrary.MovingReturnBoundary LeanLibrary.FourRayReturn LeanLibrary.WindowTransport
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.GapParameters
open LeanLibrary.AngularWindows LeanLibrary.ExternalUniformization LeanLibrary.PrimitiveDynamicAccess
open LeanLibrary.OrbitCut LeanLibrary.FullPrimaryPortrait LeanLibrary.PeriodicPointAccess

variable {c x y z u v : ℂ} {m n : ℕ} {α β : ℝ} {U : Set ℂ} {g : ℂ → ℂ}

theorem radius_injective (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (he : radiusPoint u s = radiusPoint v t) : u = v := by
  have hh : s = t := (ray_arg hu hs).2.symm.trans (he ▸ (ray_arg hv ht).2)
  subst t
  exact mul_right_cancel₀ (by exact_mod_cast (Real.exp_pos (-s)).ne' :
    (Real.exp (-s) : ℂ) ≠ 0) he

theorem ray_angular (hg : ExteriorChart c g) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    dynRay g u t ∈ angularWindow g α β ↔ u ∈ gapArc α β := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hs : 0 < p.2 := hp.2
    exact ⟨p.1,hp.1,radius_injective (direction_norm _) hu hs ht
      (hg.bijective.injOn (ray_arg (direction_norm p.1) hs).1 (ray_arg hu ht).1 he)⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(r,t),⟨hr,ht⟩,rfl⟩

theorem ray_windows (h : MarkedReturn c α β m x y U) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    dynRay (seriesAt c) u t ∈ U ↔ u ∈ openWindows α β m := by
  have hc := h.gap.landing.left.chart
  exact (in_by_windows h (ray_arg hu ht).1).trans
    (or_congr (ray_angular hc hu ht) (ray_angular hc hu ht))

theorem nonfrontier_closure (ho : IsOpen U) (hz : z ∉ frontier U) :
    z ∈ closure U ↔ z ∈ U := by
  refine ⟨fun h => ?_,fun h => subset_closure h⟩
  by_contra hn
  exact hz (ho.frontier_eq.symm ▸ ⟨h,hn⟩)

theorem landing_windows (h : MarkedReturn c α β m x y U) (hu : u ∈ allAccess (seriesAt c) z)
    (hz : z ∉ frontier U) : z ∈ U ↔ u ∈ openWindows α β m := by
  have ho := h.piece.degree.source
  have ht : Tendsto (dynRay (seriesAt c) u) (𝓝[>] 0) (𝓝 z) := hu.2
  constructor
  · intro hi
    have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨_,hs,hm⟩ := (hp.and (ht.eventually (ho.eventually_mem hi))).exists
    exact (ray_windows h hu.1 hs).mp hm
  · intro hi
    apply (nonfrontier_closure ho hz).mp
    apply isClosed_closure.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t hs
    exact subset_closure ((ray_windows h hu.1 hs).mpr hi)

theorem unit_not_vertex (h : MarkedReturn c α β m x y U) (hx : UnitTime c x n) : False := by
  have hf : (quadraticMap c)^[m+1] x = x := by
    rw [iterate_succ_apply']
    exact return_tip h.gap
  have he := (period_power (Nat.succ_pos m) (dvd_mul_right (m+1) n) hf).2
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos m),
    (period_power hx.1 (dvd_mul_left n (m+1)) hx.2.1).2,hx.2.2,one_pow] at he
  have hr : 1 < ‖value (m+1) (c,x)‖ := h.repels
  have hn := one_lt_pow₀ hr hx.1.ne'
  rw [← norm_pow,← he,norm_one] at hn
  exact (lt_irrefl _ hn)

theorem unit_off_cut (h : MarkedReturn c α β m x y U) (hz : UnitTime c z n) :
    z ∉ frontier U := by
  intro hf
  have hs : z ∈ frontier U ∩ filled c := ⟨hf,(filled_compact c).isClosed.closure_subset (unit_point_boundary hz).1⟩
  rw [filled_tips h.gap h.piece] at hs
  rcases hs with rfl|hs
  · exact unit_not_vertex h hz
  have ht := move_unit_time hz (m+1)
  rw [show z = y from hs,h.piece.preimage] at ht
  exact unit_not_vertex h ht

end LeanLibrary.Tuning
