module

public import LeanLibrary.ComplexDynamics.Surgery.Reflection

/-! Uniform positivity of the angular derivative from an interior modulus bound and real trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

theorem open_band (r : ℝ) : IsOpen (outerBand r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem eventual_band (hr : r < 1) : ∀ᶠ z in rim, z ∈ outerBand r :=
  (rim_norm.eventually (lt_mem_nhds hr)).and rim_lt

theorem rim_of_near {P : ℂ → Prop} (hp : ∀ w : ℂ, ‖w‖ = 1 → ∀ᶠ z in 𝓝 w, P z) :
    ∀ᶠ z in rim, P z := by
  let S := closedBall (0:ℂ) 1 ∩ (interior {z | P z})ᶜ
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right isOpen_interior.isClosed_compl
  rcases S.eq_empty_or_nonempty with h|h
  · filter_upwards [rim_lt] with z hz
    by_contra hn
    have hs : z ∈ S := ⟨mem_closedBall_zero_iff.mpr hz.le,fun h => hn (interior_subset h)⟩
    simp [h] at hs
  obtain ⟨w,hw,hm⟩ := hc.exists_isMaxOn h continuous_norm.continuousOn
  have ht : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw.1).lt_of_ne fun he =>
    hw.2 (mem_interior_iff_mem_nhds.mpr (hp _ he))
  filter_upwards [rim_norm.eventually (lt_mem_nhds ht),rim_lt] with z hz hz'
  by_contra hn
  exact hz.not_ge (hm (show z ∈ S from ⟨mem_closedBall_zero_iff.mpr hz'.le,
    fun h => hn (interior_subset h)⟩))

/-- Compare a power of W with the radius on a closed annulus. -/
theorem annular_barrier {W : ℂ → ℂ} (hr : 0 < r) (ht : r < 1)
    (ha : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → AnalyticAt ℂ W z)
    (hi : ∀ z : ℂ, ‖z‖ = r → ‖W z‖ < 1) (ho : ∀ z : ℂ, ‖z‖ = 1 → ‖W z‖ = 1) :
    ∃ n : ℕ, ∀ z ∈ outerBand r, ‖W z‖^n ≤ ‖z‖ := by
  have hc : ContinuousOn W (sphere 0 r) := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact (ha w hw.ge (hw.le.trans ht.le)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc.norm
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (hi x (mem_sphere_zero_iff_norm.mp hx))).eventually (gt_mem_nhds hr)).exists
  let U := (closedBall (0:ℂ) r)ᶜ ∩ ball 0 1
  have hu : closure U ⊆ (ball (0:ℂ) r)ᶜ ∩ closedBall 0 1 := by
    apply closure_minimal _ (isOpen_ball.isClosed_compl.inter isClosed_closedBall)
    exact inter_subset_inter (compl_subset_compl.mpr ball_subset_closedBall) ball_subset_closedBall
  have hd : DifferentiableOn ℂ (fun z => W z^n / z) (closure U) := by
    intro w hw
    have hl := le_of_not_gt (mt mem_ball_zero_iff.mpr (hu hw).1)
    exact (((ha w hl (mem_closedBall_zero_iff.mp (hu hw).2)).differentiableAt.pow n).div
      differentiableAt_id (norm_pos_iff.mp (hr.trans_le hl))).differentiableWithinAt
  have hb : ∀ w ∈ frontier U, ‖W w^n / w‖ ≤ 1 := by
    intro w hw
    rw [norm_div,norm_pow]
    rcases frontier_inter_subset _ _ hw with h|h
    · have he := h.1
      rw [frontier_compl,frontier_closedBall _ hr.ne'] at he
      rw [mem_sphere_zero_iff_norm.mp he,div_le_one hr]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hm he) n).trans hn.le
    · have he := h.2
      rw [frontier_ball _ one_pos.ne',mem_sphere_zero_iff_norm] at he
      simp [ho _ he,he]
  refine ⟨n,fun z hz => ?_⟩
  have hz' : z ∈ U := ⟨mt mem_closedBall_zero_iff.mp hz.1.not_ge,mem_ball_zero_iff.mpr hz.2⟩
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset
    (show U ⊆ ball (0:ℂ) 1 from inter_subset_right)) hd.diffContOnCl hb (subset_closure hz')
  rwa [norm_div,norm_pow,div_le_one (hr.trans hz.1)] at hh

theorem slope_boundary (hz : ‖z‖ = 1) (hq : AnalyticAt ℂ q z) (he : (q z).re = 0)
    (ht : r < 1) {n : ℕ} (hb : ∀ w ∈ outerBand r, ‖w^d * Complex.exp (q w)‖^n ≤ ‖w‖) :
    0 < ((d:ℂ) + z * deriv q z).re := by
  let F (t : ℝ) := (n:ℝ) * (d * Real.log t + (q (t*z)).re) - Real.log t
  have hh : HasDerivAt (fun t : ℂ => q (t*z)) (deriv q z * z) ((1:ℝ):ℂ) := by
    have hc : HasDerivAt q (deriv q z) (((1:ℝ):ℂ) * z) := by
      simpa using hq.differentiableAt.hasDerivAt
    simpa [comp_def] using hc.comp ((1:ℝ):ℂ) ((hasDerivAt_id' _).mul_const z)
  have hl := Real.hasDerivAt_log (x:=1) one_ne_zero
  have hd : HasDerivAt F ((n:ℝ) * (d * (1:ℝ)⁻¹ + (deriv q z * z).re) - (1:ℝ)⁻¹) 1 :=
    (((hl.const_mul (d:ℝ)).add hh.real_of_complex).const_mul (n:ℝ)).sub hl
  have h₀ : F 1 = 0 := by simp [F,he]
  have hs : ∀ᶠ t : ℝ in 𝓝[<] 1, F t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with t h₁ h₂ h₃
    have hp : 0 < t := h₃
    have hnorm : ‖(t:ℂ)*z‖ = t := by simp [hz,abs_of_pos hp]
    have h := hb (t*z) ⟨hnorm.symm ▸ h₂,hnorm.symm ▸ h₁⟩
    rw [norm_mul,norm_pow,Complex.norm_exp,hnorm] at h
    have hh' := Real.log_le_log (by positivity) h
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hh'
    exact sub_nonpos.mpr hh'
  have hu := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE 1)
  have hp := ge_of_tendsto hu (show ∀ᶠ t : ℝ in 𝓝[<] 1, 0 ≤ _root_.slope F 1 t from by
    filter_upwards [hs,self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field,h₀,sub_zero]
    rw [← neg_div_neg_eq]
    exact div_nonneg (neg_nonneg.mpr ht) (neg_nonneg.mpr (sub_nonpos.mpr (le_of_lt ht'))))
  rw [Complex.add_re,Complex.natCast_re,mul_comm z]
  simp only [inv_one,mul_one] at hp
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) h]

/-- The angular condition for interpolation follows from the trace of the
modulus. No differentiable parametrization of either boundary is needed. -/
theorem eventual_slope (hr : 0 < r) (ht : r < 1) (hq : AnalyticOnNhd ℂ q (outerBand r))
    (hl : Tendsto (fun z => (q z).re) rim (𝓝 0))
    (hi : ∀ z ∈ outerBand r, ‖z^d * Complex.exp (q z)‖ < 1) :
    ∀ᶠ z in rim, 0 < ((d:ℂ) + z * deriv q z).re := by
  obtain ⟨Q,he,ha⟩ := reflect_real hr ht hq hl
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  have hd : AnalyticOnNhd ℂ Q (outerBand r) := fun z hz =>
    (hq z hz).congr (he.eventuallyEq_of_mem ((open_band r).mem_nhds hz))
  let W (z : ℂ) := z^d * Complex.exp (Q z)
  have hw (z : ℂ) (hz : s ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) : AnalyticAt ℂ W z := by
    have hu : AnalyticAt ℂ Q z := hz'.eq_or_lt.elim
      (fun h => (ha _ h).1) (fun h => hd z ⟨hs.trans_le hz,h⟩)
    exact (analyticAt_id.pow _).mul hu.cexp
  obtain ⟨n,hn⟩ := annular_barrier (hr.trans hs) hs' hw (fun z hz => by
    have hm : z ∈ outerBand r := ⟨by linarith, by linarith⟩
    simpa only [W,← he hm] using hi z hm) (fun z hz => by
      simp [W,Complex.norm_exp,hz,(ha z hz).2])
  have hu : ∀ᶠ z in rim, 0 < ((d:ℂ) + z * deriv Q z).re := by
    refine rim_of_near fun w hw => ?_
    have hcont : ContinuousAt (fun z => ((d:ℂ) + z * deriv Q z).re) w :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.add
        (continuousAt_id.mul (ha _ hw).1.deriv.continuousAt))
    exact hcont.eventually (lt_mem_nhds (slope_boundary hw (ha _ hw).1 (ha _ hw).2 hs' hn))
  filter_upwards [eventual_band ht,hu] with z hz hz'
  rwa [(he.eventuallyEq_of_mem ((open_band r).mem_nhds hz)).deriv_eq]

end LeanLibrary.Surgery
