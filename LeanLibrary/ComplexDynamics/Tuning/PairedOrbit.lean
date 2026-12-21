module

public import LeanLibrary.ComplexDynamics.Tuning.RayOffset

/-! A paired backward orbit and the mean of the logarithmic conjugacy increment. -/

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

variable {A : ℂ} {δ : ℝ} {Y : ℕ → ℂ}
open LeanLibrary.HyperbolicComponents
variable {H : ℂ ≃ₜ ℂ} {l F G : ℂ → ℂ} {d b : ℂ}

private theorem germ_power (hf : Continuous F) (hx : F x = x)
    (he : ∀ᶠ z in 𝓝 x, H (F z) = G (H z)) (n : ℕ) :
    ∀ᶠ z in 𝓝 x, H (F^[n] z) = G^[n] (H z) := by
  induction n with
  | zero => exact .of_forall fun _ => rfl
  | succ n ih =>
    have ht := (hf.iterate n).tendsto x
    rw [((show IsFixedPt F x from hx).iterate n).eq] at ht
    filter_upwards [ih,ht.eventually he] with z hz hz'
    rw [iterate_succ_apply',iterate_succ_apply',hz',hz]

/-- A common backward orbit for the physical ray and its image, with
no assertion that the image path itself is radial. -/
theorem paired_orbit (hp : 0 < p) (hq : 0 < q)
    (h : ExteriorChart c g) (hx : (quadraticMap c)^[p] x = x)
    (he : ∀ᶠ z in 𝓝 x, H ((quadraticMap c)^[p] z) = quadraticMap d (H z))
    (hu : periodicDirection (p*q) u) (hl : Lands g u x) :
    ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop (𝓝[>] 0) ∧
      (∀ n, (quadraticMap c)^[p*q] (dynRay g u (T (n+1))) = dynRay g u (T n)) ∧
      (∀ n, (quadraticMap d)^[q] (H (dynRay g u (T (n+1)))) = H (dynRay g u (T n))) := by
  have hd := power_lower (Nat.mul_pos hp hq)
  have hg := germ_power ((differentiable_quadraticMap c).continuous.iterate p) hx he q
  obtain ⟨r,hr,hhr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually hg)
  let T := rayDepth (2^(p*q)) (r/2)
  have ht := half_pos (show 0 < r from hr)
  have hh (n : ℕ) : (quadraticMap c)^[p*q] (dynRay g u (T (n+1))) = dynRay g u (T n) := by
    unfold T
    rw [ray_iterate h.toExternalSeries hu.1 (rayDepth_pos hd ht _),hu.2,rayDepth_step hd]
  refine ⟨T,rayDepth_pos hd ht,rayDepth_limit hd ht,hh,fun n => ?_⟩
  have hl' : T (n+1) ≤ r/2 := by
    simpa [T,rayDepth] using rayDepth_le hd ht (Nat.zero_le (n+1))
  have hs : T (n+1) ∈ Ioo 0 r := ⟨rayDepth_pos hd ht _,hl'.trans_lt (half_lt_self hr)⟩
  rw [← show H (((quadraticMap c)^[p])^[q] (dynRay g u (T (n+1)))) = _ from hhr hs,
    ← iterate_mul,hh]

theorem orbit_log_mean (hx : F x = x) (hf : HasDerivAt F a x) (ha : a ≠ 0)
    (hl : Tendsto (fun z => l (F z)-l z) (𝓝[≠] x) (𝓝 b))
    (ht : Tendsto Z atTop (𝓝[≠] x)) (he : ∀ n, F^[q] (Z (n+1)) = Z n) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ‖l (Z n)‖) atTop (𝓝 (q*‖b‖)) := by
  have hh := hf.tendsto_nhdsNE ha
  rw [hx] at hh
  have hs : Tendsto (fun n => l (Z n) - l (Z (n+1))) atTop (𝓝 ((q:ℂ)*b)) := by
    apply ((telescoping hh hl q).comp (ht.comp (tendsto_add_atTop_nat 1))).congr
    intro n
    rw [comp_apply,comp_apply,he]
  simpa only [comp_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    norm_neg,norm_mul,Complex.norm_natCast] using (mean_decrement (u := l ∘ Z) hs).norm

theorem mean_estimate {R : ℝ} (hq : 0 < q)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ‖Z n‖) atTop (𝓝 (q*‖b‖)))
    (hb : ∀ᶠ n : ℕ in atTop, ‖Z n‖ ≤ R + ε*q*n) :
    ‖b‖ ≤ ε := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs := (hi.mul_const R).add_const ((q:ℝ)*ε)
  rw [zero_mul,zero_add] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ)<q)
  refine le_of_tendsto_of_tendsto ht hs ?_
  filter_upwards [hb,eventually_gt_atTop 0] with n hn hn'
  refine (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  have hh := (Nat.cast_pos (α := ℝ)).mpr hn'
  field_simp

end LeanLibrary.Tuning
