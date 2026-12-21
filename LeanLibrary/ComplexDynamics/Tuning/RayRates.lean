module

public import LeanLibrary.ComplexDynamics.Tuning.RayPacking

/-! Uniform bounds for simultaneous exponential approach along external rays. -/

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


theorem sample_bound (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hd : 2 ≤ D) (ht : 0 < t) (hs : t*(2*D) < 1) (i j : ℕ) :
    ‖raySample B D t u (i+j) - raySample B D t u i‖ ≤ (j:ℝ)*rayStepBound D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (raySample B D t u (i+j)) _).trans
      (add_le_add (sample_step h hb hu hd ht hs _) ih)

theorem sample_init (hb : diskLog g x B) (D : ℝ) (ht : 0 < t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℂ, ‖u‖ = 1 → |(raySample B D t u 0).re| ≤ A := by
  have hc : ContinuousOn (fun u => B (radiusPoint u t) + (t:ℂ)) (sphere 0 1) :=
    (hb.1.comp (show ContinuousOn (fun u => radiusPoint u t) (sphere 0 1) by
      unfold radiusPoint; fun_prop)
      fun _ hu => (ray_arg (mem_sphere_zero_iff_norm.mp hu) ht).1.1).add continuousOn_const
  obtain ⟨A,hA⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨|A|,abs_nonneg _,fun u hu => ?_⟩
  simp only [raySample,rayDepth,pow_zero,div_one,rayLog,sub_re,log_re,hu,Real.log_one,sub_zero]
  exact (Complex.abs_re_le_norm _).trans
    ((hA u (mem_sphere_zero_iff_norm.mpr hu)).trans (le_abs_self _))

private theorem sum_lower {L R : Fin N → ℂ} {A T : ℝ}
    (hL : ∀ a, |(L a).re| ≤ A) (hR : ∀ a, (R a).re ≤ -T) :
    (N:ℝ)*(T-A) ≤ ∑ a, ‖R a - L a‖ := by
  have hh (a : Fin N) : T-A ≤ ‖R a - L a‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [sub_re]
    linarith [(abs_le.mp (hL a)).1,hR a,neg_le_abs ((R a).re - (L a).re)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hh a)

/-- Given an exponential rate, only boundedly many separated directions
can reach this rate at a common depth. The directions may change with n.
The bound N is uniform in the parameter and in the filled point. -/
theorem ray_rate_bound (hd : 2 ≤ D) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {g B : ℂ → ℂ} {c x : ℂ} {t : ℝ},
      ExteriorChart c g → diskLog g x B → 0 < t → t*(2*D) < 1 →
      ∀ᶠ n : ℕ in atTop, ∀ u : Fin N → ℂ, (∀ a, ‖u a‖ = 1) →
        (∀ a b, a ≠ b → 8*t*D < dist (u a) (u b)) →
        ∃ a, -(ε*n) < (raySample B D t (u a) n).re := by
  obtain ⟨P,hP,hpack⟩ := ray_packing hd (half_pos hε)
  have hc := rayStepBound_nonneg D
  obtain ⟨N,hN⟩ := exists_nat_gt (4*P*rayStepBound D/ε)
  have hp : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hgap : 0 < (N:ℝ)*ε/2 - 2*P*rayStepBound D := by
    linarith [(div_lt_iff₀ hε).mp hN]
  refine ⟨N,by exact_mod_cast hp,?_⟩
  intro g B c x t h hb ht hs
  obtain ⟨A,hA,hL⟩ := sample_init hb D ht
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hgap).eventually
    (eventually_gt_atTop (N*A + P*(2*A+1)))] with n hn
  intro u hu hsep
  by_contra! hbad
  have hl := sum_lower (fun a => hL (u a) (hu a)) hbad
  have hh := hpack (n := n) h hb ht hs (show 0 ≤ A + n*rayStepBound D by positivity) u hu hsep
    (by
      intro a i hi
      have hi' := sample_bound h hb (hu a) hd ht hs 0 i
      rw [zero_add] at hi'
      have hi'' := (Complex.abs_re_le_norm _).trans
        (hi'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hc))
      rw [sub_re] at hi''
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hi'').1,(abs_le.mp (hL _ (hu a))).1],
        by linarith [(abs_le.mp hi'').2,(abs_le.mp (hL _ (hu a))).2]⟩)
  linarith

end LeanLibrary.Tuning
