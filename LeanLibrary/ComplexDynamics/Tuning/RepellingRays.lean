module

public import LeanLibrary.ComplexDynamics.Tuning.OrbitLanding

/-! Uniform periodic access at repelling periodic points without postcritical separation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}

open LeanLibrary.QuadraticRigidity LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster
open LeanLibrary.PeriodicLanding LeanLibrary.RepellingDisk
variable {p q : ℕ} {a : ℂ} {Z U : ℕ → ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.JuliaExpansion


theorem exterior_coordinates (h : ExteriorChart c g) (hz : z ∈ outside c) :
    ∃ u : ℂ, ∃ t : ℝ, ‖u‖ = 1 ∧ 0 < t ∧ dynRay g u t = z := by
  obtain ⟨w,hw,rfl⟩ := h.bijective.surjOn hz
  have hn := (Real.exp_pos (-depth w)).ne'
  refine ⟨w / (Real.exp (-depth w):ℂ),depth w,?_,depth_pos hw,?_⟩
  · rw [norm_div,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,depth_radius hw,div_self hn]
  · rw [dynRay,radiusPoint,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hn)]

theorem ray_coordinates_inj (h : ExteriorChart c g) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : 0 < t) (hs : 0 < s) (he : dynRay g u t = dynRay g v s) :
    u = v ∧ t = s := by
  have hh := h.bijective.injOn (ray_arg hu ht).1 (ray_arg hv hs).1 he
  have heq := congrArg depth hh
  rw [(ray_arg hu ht).2,(ray_arg hv hs).2] at heq
  subst s
  exact ⟨mul_right_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hh,rfl⟩

theorem backward_coordinates (h : ExteriorChart c g) (hp : 0 < p)
    (ho : ∀ n, Z n ∈ outside c) (he : ∀ n, (quadraticMap c)^[p] (Z (n+1)) = Z n) :
    ∃ t : ℝ, ∃ U : ℕ → ℂ, 0 < t ∧ (∀ n, ‖U n‖ = 1) ∧
      (∀ n, squareIter p (U (n+1)) = U n) ∧
      ∀ n, dynRay g (U n) (rayDepth (2^p) t n) = Z n := by
  choose U T hu ht hZ using fun n => exterior_coordinates h (ho n)
  have hh (n : ℕ) : squareIter p (U (n+1)) = U n ∧ 2^p * T (n+1) = T n :=
    ray_coordinates_inj h (power_direction_norm (hu _) _) (hu _)
      (mul_pos (by positivity) (ht _)) (ht _) (by
        rw [← ray_iterate h.toExternalSeries (hu _) (ht _),hZ,hZ,he])
  refine ⟨T 0,U,ht 0,hu,fun n => (hh n).1,fun n => ?_⟩
  have hT : rayDepth (2^p) (T 0) n = T n := by
    induction n with
    | zero => simp [rayDepth]
    | succ n ih =>
      apply mul_left_cancel₀ (by positivity : (2:ℝ)^p ≠ 0)
      rw [rayDepth_step (power_lower hp),(hh n).2,ih]
  rw [hT,hZ]

theorem backward_fast (hg : ExternalSeries c g) (hx : (quadraticMap c)^[p] x = x)
    (hε : 0 < ε) (ha : ε < Real.log ‖deriv ((quadraticMap c)^[p]) x‖)
    (hb : diskLog g x B) (hp : 0 < p)
    (ht : 0 < t) (hu : ∀ n, ‖U n‖ = 1) (he : ∀ n, squareIter p (U (n+1)) = U n)
    (hl : Tendsto (fun n => dynRay g (U n) (rayDepth (2^p) t n)) atTop (𝓝 x)) :
    ∀ᶠ n : ℕ in atTop, (raySample B (2^p) t (U n) n).re ≤ -(ε*n) := by
  let Z (n : ℕ) := dynRay g (U n) (rayDepth (2^p) t n)
  have hd := power_lower hp
  have hn (n : ℕ) : Z n ≠ x := sub_ne_zero.mp (by
    unfold Z
    rw [← exp_rayLog hb (hu _) (rayDepth_pos hd ht _)]
    exact Complex.exp_ne_zero _)
  have hh (n : ℕ) : (quadraticMap c)^[p] (Z (n+1)) = Z n := by
    unfold Z
    rw [ray_iterate (g := g) (c := c) hg (hu _) (rayDepth_pos hd ht _),
      he,rayDepth_step hd]
  have hda : deriv ((quadraticMap c)^[p]) x ≠ 0 := by
    intro h
    rw [h,norm_zero,Real.log_zero] at ha
    linarith
  have hs := backward_scale (((differentiable_quadraticMap c).iterate p) x).hasDerivAt
    hx hda (tendsto_nhdsWithin_iff.mpr ⟨hl,.of_forall hn⟩) hn hh
  filter_upwards [hs.eventually_const_lt ha,eventually_gt_atTop 0] with n hh hn'
  rw [raySample,re_rayLog hb (hu _) (rayDepth_pos hd ht _)]
  have he' := (lt_inv_mul_iff₀ (Nat.cast_pos.mpr hn')).mp hh
  linarith

/-- Uniform access theorem for an arbitrary connected quadratic Julia set.
The period bound depends only on the iterate and the logarithmic gap. -/
theorem uniform_repelling_ray (hp : 0 < p) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ {g : ℂ → ℂ} {c x : ℂ}, ExteriorChart c g →
      (quadraticMap c)^[p] x = x → ε < Real.log ‖deriv ((quadraticMap c)^[p]) x‖ →
      ∃ v, ‖v‖ = 1 ∧ squareIter (p*q) v = v ∧ Lands g v x := by
  obtain ⟨q,hq,hl⟩ := fast_landing hp hε
  refine ⟨q,hq,?_⟩
  intro g c x h hx ha
  have hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖ :=
    lt_of_not_ge fun h => (hε.trans ha).not_ge (Real.log_nonpos (norm_nonneg _) h)
  have hj : x ∈ juliaBoundary c := by
    rw [boundary_julia]
    exact repelling_in_julia hp hx hr
  rw [juliaBoundary,frontier_eq_closure_inter_closure,(filled_compact c).isClosed.closure_eq] at hj
  obtain ⟨B,hb⟩ := disk_log_exists h.toExternalSeries hj.1
  have hacc : ∃ᶠ z in 𝓝[≠] x, z ∈ outside c := by
    apply frequently_nhdsWithin_iff.mpr
    exact (mem_closure_iff_frequently.mp hj.2).mono fun z hz =>
      ⟨outside_iff.mpr hz,fun he => hz ((show z = x from he).symm ▸ hj.1)⟩
  obtain ⟨Z,hZ,_,ho,he⟩ := backward_orbit_in
    (((differentiable_quadraticMap c).iterate p).analyticAt x) hx hr hacc
    (fun z hz => outside_iff.mpr (fun h => outside_iff.mp hz ((filled_iter_iff c z p).mpr h)))
  obtain ⟨t,U,ht,hu,he',hz⟩ := backward_coordinates h hp ho he
  have ht' := (tendsto_nhdsWithin_iff.mp hZ).1.congr (fun n => (hz n).symm)
  exact hl h hb ht hu he' (backward_fast h.toExternalSeries hx hε ha hb hp ht hu he' ht') ht'

end LeanLibrary.Tuning
