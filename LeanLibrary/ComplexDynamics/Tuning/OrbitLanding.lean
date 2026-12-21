module

public import LeanLibrary.ComplexDynamics.Tuning.AngularLimit

/-! Periodic access from a fast exterior inverse orbit. -/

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


theorem power_lower (hp : 0 < p) : 2 ≤ (2:ℝ)^p := by
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ p from hp)

theorem index_multiple (hq : 0 < q) : Tendsto (fun n : ℕ => q*n) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ q*n from Nat.le_mul_of_pos_left n hq) tendsto_id

theorem power_depth (p q : ℕ) (t : ℝ) (i : ℕ) :
    rayDepth (2^p) t (q*i) = rayDepth (2^(p*q)) t i := by
  rw [rayDepth,rayDepth,pow_mul,← pow_mul (2:ℝ) p q]

private theorem tilted_ray (g : ℂ → ℂ) {A : ℂ} (ht : 0 < t)
    (hu : ‖u‖ = 1) (hp : 0 < p) (n : ℕ) :
    dynRay g (u * Complex.exp (A/(↑((2:ℕ)^p):ℂ)^n)) (rayDepth (2^p) t n) =
      rescale g (radiusPoint u (rayDepth (2^p) t n)) (1-A/(t:ℂ)) := by
  rw [dynRay,rescale,rescaledArg,(ray_arg hu (rayDepth_pos (power_lower hp) ht n)).2,
    sub_sub_cancel]
  have he : (rayDepth (2^p) t n:ℂ) * (A / (t:ℂ)) = A/(↑((2:ℕ)^p):ℂ)^n := by
    have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    unfold rayDepth
    push_cast
    field_simp
  rw [he,radiusPoint,radiusPoint,mul_right_comm u]

/-- Identify a radial endpoint from a sequence on an exponential arc.
Constancy of exterior rescaling limits suffices without local connectivity. -/
theorem arc_landing (h : ExteriorChart c g) (ht : 0 < t) (hp : 0 < p)
    (hu : ‖u‖ = 1) (he : squareIter p u = u) {A : ℂ} (hA : A.re = 0)
    (hz : Tendsto (fun n : ℕ =>
      dynRay g (u * Complex.exp (A/(↑((2:ℕ)^p):ℂ)^n)) (rayDepth (2^p) t n)) atTop (𝓝 x)) :
    Lands g u x := by
  obtain ⟨y,_,hy,_⟩ := periodic_landing h hu hp he
  let a (n : ℕ) := radiusPoint u (rayDepth (2^p) t n)
  have ht' := rayDepth_limit (power_lower hp) ht
  have ha (n : ℕ) := ray_arg hu (rayDepth_pos (power_lower hp) ht n)
  have hap : Approach a := ⟨fun n => (ha n).1,
    (tendsto_nhdsWithin_iff.mp ht').1.congr fun n => (ha n).2.symm⟩
  obtain ⟨s,f,hf⟩ := cluster_exists h.toExternalSeries hap right_properties.1
  have hw : 1 - A/(t:ℂ) ∈ InvariantScale.rightPlane := by
    change 0 < (1-A/(t:ℂ)).re
    simp [div_ofReal_re,hA]
  have h₁ : Tendsto (fun n => rescale g (a (s n)) 1) atTop (𝓝 y) :=
    ((hy.comp ht').comp hf.increasing.tendsto_atTop).congr (fun _ => (rescale_one _ _).symm)
  have h₂ : Tendsto (fun n => rescale g (a (s n)) (1-A/(t:ℂ))) atTop (𝓝 x) :=
    (hz.comp hf.increasing.tendsto_atTop).congr (fun _ => tilted_ray g ht hu hp _)
  have e₁ := tendsto_nhds_unique h₁ (hf.limit.tendsto_at right_properties.2.2)
  have e₂ := tendsto_nhds_unique h₂ (hf.limit.tendsto_at hw)
  rwa [e₂,cluster_constant h.toExternalSeries hap hf _ hw,← e₁]

/-- Every exterior inverse orbit of positive exponential rate determines
a periodic landing ray. A common multiple of the periods depends only
on the return time and a lower bound for the rate. -/
theorem fast_landing (hp : 0 < p) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∀ {g B : ℂ → ℂ} {c x : ℂ} {t : ℝ} {U : ℕ → ℂ},
      ExteriorChart c g → diskLog g x B → 0 < t → (∀ n, ‖U n‖ = 1) →
      (∀ n, squareIter p (U (n+1)) = U n) →
      (∀ᶠ n : ℕ in atTop, (raySample B (2^p) t (U n) n).re ≤ -(ε*n)) →
      Tendsto (fun n => dynRay g (U n) (rayDepth (2^p) t n)) atTop (𝓝 x) →
      ∃ v, ‖v‖ = 1 ∧ squareIter (p*q) v = v ∧ Lands g v x := by
  obtain ⟨N,_,hN⟩ := fast_collision (power_lower hp) hε
  let q := N.factorial
  have hq : 0 < q := Nat.factorial_pos _
  refine ⟨q,hq,?_⟩
  intro g B c x t U h hb ht hu he hfast hx
  have hrec := backward_recurrence (show Continuous (squareIter p) by
    unfold squareIter; fun_prop) hu he (hN h hb ht hu hfast)
  have hm : 1 < (2:ℕ)^(p*q) := one_lt_pow₀ (by decide) (Nat.mul_pos hp hq).ne'
  have heq (n : ℕ) : U (q*(n+1))^(2^(p*q)) = U (q*n) := by
    rw [Nat.mul_succ,← squareIter,← iter_squareIter,backward_iter he]
  have hl : Tendsto (fun n => U (q*n)^(2^(p*q)) - U (q*n)) atTop (𝓝 0) := by
    simp only [iter_squareIter,squareIter] at hrec
    exact hrec.comp (index_multiple hq)
  obtain ⟨v,A,hv,hv',hA,hvA⟩ := inverse_power_arc (U := fun n => U (q*n)) hm
    (fun n => hu _) heq hl
  refine ⟨v,hv,hv',arc_landing h ht (Nat.mul_pos hp hq) hv hv' hA ?_⟩
  apply (hx.comp (index_multiple hq)).congr'
  filter_upwards [hvA] with n hn
  rw [comp_apply,hn,power_depth]

end LeanLibrary.Tuning
