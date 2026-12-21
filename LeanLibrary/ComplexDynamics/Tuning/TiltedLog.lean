module

public import LeanLibrary.ComplexDynamics.Tuning.RootTargetNorm

/-! Comparison of tilted exterior backward orbits with radial logarithms. -/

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

private theorem probe_covers (hA : A.re = 1) :
    ∃ D : ℝ, 2 ≤ D ∧ ∃ w ∈ unitBall, probeMap D w = A := by
  have hn : A ≠ 0 := by rintro rfl; simp at hA
  have hm : ‖1-A⁻¹‖ < 1 := by
    have hh : ‖A-1‖^2 < ‖A‖^2 := by
      rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_sub,normSq_one,map_one,mul_one,hA]
      linarith
    rw [show 1-A⁻¹ = (A-1)/A by rw [sub_div,div_self hn,one_div],norm_div,
      div_lt_one (norm_pos_iff.mpr hn)]
    nlinarith [norm_nonneg A,norm_nonneg (A-1)]
  let D := 2+1/(1-‖1-A⁻¹‖)
  have hd : 2 ≤ D := le_add_of_nonneg_right (by have := sub_pos.mpr hm; positivity)
  have hr : ‖1-A⁻¹‖ < radiusRatio D := by
    rw [radiusRatio,lt_sub_comm,div_lt_iff₀ (by linarith : 0 < 2*D)]
    have he := mul_div_cancel₀ (1:ℝ) (sub_pos.mpr hm).ne'
    unfold D
    linarith
  have hr' := probe_ratio_pos hd
  refine ⟨D,hd,(1-A⁻¹)/(radiusRatio D:ℂ),?_,?_⟩
  · rw [unitBall,mem_ball_zero_iff,norm_div,norm_real,Real.norm_of_nonneg hr'.le,div_lt_one hr']
    exact hr
  rw [probeMap,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr'.ne'),sub_sub_cancel,inv_inv]

/-- At fixed slope in the logarithmic right half-plane, the disk logarithm
and its radial counterpart differ by a bounded amount. The bound can
depend on the slope, but is independent of depth. -/
theorem tilted_bound (h : ExteriorChart c g) (hb : diskLog g x B) (hu : ‖u‖ = 1)
    (hA : A.re = 1) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖B (u * Complex.exp (-(t:ℂ)*A)) - rayLog B u t‖ ≤ C := by
  obtain ⟨D,hd,w,hw,he⟩ := probe_covers hA
  refine ⟨omitFactor w * ‖2*(Real.pi:ℂ)*I‖ + (‖Complex.log u‖ + ‖A‖),?_⟩
  have htend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,htend.eventually_lt_const one_pos,
    (htend.mul_const (2*D)).eventually_lt_const (by simp : (0:ℝ)*(2*D)<1)] with t ht ht' hs
  obtain ⟨ha,hi⟩ := logProbe_regular h hb hu hd ht hs
  have hh := disk_omission ha (fun _ hz _ hw he => hi hz hw (congrArg Complex.exp he))
    hw (logProbe_omits h hb hu hd ht hs)
  rw [(logProbe_values B u hd t).1,add_sub_cancel_left] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (logProbe B u D t w) _).trans ?_
  rw [add_comm]
  apply add_le_add hh
  rw [logProbe,probeArg,he,show ∀ z l r : ℂ, z - (z+l-r) = r-l from by intros; ring]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_real,Real.norm_of_nonneg (show 0 ≤ t from le_of_lt ht)]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'.le

theorem tilt_orbit (h : ExteriorChart c g) (hb : diskLog g x B)
    (hp : 0 < p) (ht : 0 < t) (hu : ∀ n, ‖U n‖ = 1)
    (he : ∀ n, squareIter p (U (n+1)) = U n)
    (hl : Tendsto (fun n => radiusPoint (U n) (rayDepth (2^p) t n)) atTop (𝓝 v))
    (hv : ‖v‖ = 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖B (radiusPoint (U n) (rayDepth (2^p) t n)) -
      raySample B (2^p) t v n‖ ≤ C := by
  have hs := rayDepth_limit (power_lower hp) ht
  have hh : Tendsto (fun n => (Real.exp (-rayDepth (2^p) t n):ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_iff.mp hs).1.neg.rexp.ofReal
  have hl' : Tendsto U atTop (𝓝 v) := by
    have hj := hl.div hh one_ne_zero
    rw [div_one] at hj
    exact hj.congr fun n => mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hp' : Tendsto (fun n => U n^(2^p)-U n) atTop (𝓝 0) := by
    have he' : v^(2^p) = v := tendsto_nhds_unique
      ((hl'.comp (tendsto_add_atTop_nat 1)).pow (2^p)) (hl'.congr fun n => (he n).symm)
    simpa only [he',sub_self] using (hl'.pow (2^p)).sub hl'
  obtain ⟨a,A,_,_,hA,hvA⟩ := inverse_power_arc
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne') hu he hp'
  have ht' : Tendsto (fun n : ℕ => A/(↑((2:ℕ)^p):ℂ)^n) atTop (𝓝 0) := by
    have ht'' : Tendsto (fun n : ℕ => (1:ℝ) / ((2:ℝ)^p)^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
        (by linarith [power_lower hp] : (1:ℝ) < 2^p))
    simpa [div_eq_mul_inv] using ht''.ofReal.const_mul A
  have heq : v = a := by
    have hlim := ht'.cexp.const_mul a
    rw [Complex.exp_zero,mul_one] at hlim
    exact tendsto_nhds_unique hl' (hlim.congr' (hvA.mono fun _ h => h.symm))
  subst a
  obtain ⟨C,hC⟩ := tilted_bound h hb hv (A := 1-A/(t:ℂ)) (by simp [div_ofReal_re,hA])
  refine ⟨C,?_⟩
  filter_upwards [hvA, hs.eventually hC] with n hn hC'
  have ht₀ := ofReal_ne_zero.mpr ht.ne'
  have ht₁ : -(rayDepth (2^p) t n:ℂ)*(1-A/(t:ℂ)) =
      A/(↑((2:ℕ)^p):ℂ)^n + -(rayDepth (2^p) t n:ℂ) := by
    unfold rayDepth
    push_cast
    field_simp
    ring
  rw [ht₁,Complex.exp_add,← mul_assoc,← hn,← ofReal_neg,← ofReal_exp] at hC'
  exact hC'

end LeanLibrary.Tuning
