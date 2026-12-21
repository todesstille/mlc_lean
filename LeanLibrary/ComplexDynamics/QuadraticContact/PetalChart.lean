/-
Adapted from the PaperLib contributors, Apache-2.0, see PaperLib/LICENSE.
Source: google-deepmind/formal-papers at 91adefe6461210c45db016e24d90cbff62062886
PaperLib/Dynamics/Complex/ParabolicMandelbrot.lean, lines 407–712 and 729–837.

Changes in LeanLibrary: selected local chart and derivative lemmas, changed
imports, namespace and visibility, parametrized the petal construction by
an arbitrary admissible root u and retained the explicit formula for ι.
-/
module

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.BranchLogRoot

public section

open Filter Function Metric Polynomial Set Complex
open scoped Polynomial Real Topology

namespace LeanLibrary.QuadraticContact

private lemma exists_quadratic_step_lift_ball {c c₀ : ℂ} {A : Set ℂ}
    (hpre : quadraticMap c ⁻¹' A = A) (hc_not : c ∉ A) {r : ℝ} (hr : 0 < r) (w : ℂ)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball c₀ r)) (hg_maps : MapsTo g (ball c₀ r) A)
    (hg0 : g c₀ = quadraticMap c w) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball c₀ r) ∧ MapsTo s (ball c₀ r) A ∧ s c₀ = w ∧
      ∀ u ∈ ball c₀ r, quadraticMap c (s u) = g u := by
  have hsc : IsSimplyConnected (ball c₀ r) := by
    have : ContractibleSpace (ball c₀ r) :=
      Convex.contractibleSpace (convex_ball c₀ r) (Metric.nonempty_ball.mpr hr)
    exact SimplyConnectedSpace.ofContractible _
  have hh_ne : (0 : ℂ) ∉ (fun u ↦ g u - c) '' ball c₀ r := by
    rintro ⟨u, hu, hu0⟩; exact hc_not (sub_eq_zero.mp hu0 ▸ hg_maps hu)
  obtain ⟨f, hf_diff, hf_sq⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball (hg_diff.sub_const c) hh_ne two_ne_zero
  have hf0_sq : f c₀ ^ 2 = w ^ 2 := by
    have h0 := hf_sq (mem_ball_self hr); dsimp only at h0
    rwa [hg0, quadraticMap_def, add_sub_cancel_right] at h0
  have hq_eq : ∀ u ∈ ball c₀ r, quadraticMap c (f u) = g u := fun u hu ↦ by
    have h := hf_sq hu; dsimp only at h; rw [quadraticMap_def, h, sub_add_cancel]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf0_sq with hf0 | hf0
  · refine ⟨f, hf_diff, fun u hu ↦ (Set.ext_iff.mp hpre (f u)).mp ?_, hf0, hq_eq⟩
    change quadraticMap c (f u) ∈ A; rw [hq_eq u hu]; exact hg_maps hu
  · have hq_neg : ∀ u ∈ ball c₀ r, quadraticMap c (-f u) = g u := fun u hu ↦ by
      rw [quadraticMap_def, neg_sq, ← quadraticMap_def, hq_eq u hu]
    refine ⟨fun u ↦ -f u, hf_diff.neg, fun u hu ↦ (Set.ext_iff.mp hpre (-f u)).mp ?_,
      by dsimp only; rw [hf0, neg_neg], hq_neg⟩
    change quadraticMap c (-f u) ∈ A; rw [hq_neg u hu]; exact hg_maps hu

private lemma exists_quadratic_iterate_lift_ball {c c₀ z₀ : ℂ} {A : Set ℂ}
    (hpre : quadraticMap c ⁻¹' A = A) (hc_not : c ∉ A) {r : ℝ} (hr : 0 < r) :
    ∀ (m : ℕ) {g : ℂ → ℂ}, DifferentiableOn ℂ g (ball c₀ r) → MapsTo g (ball c₀ r) A →
        g c₀ = (quadraticMap c)^[m] z₀ →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c₀ r) ∧ MapsTo h (ball c₀ r) A ∧ h c₀ = z₀ ∧
        ∀ u ∈ ball c₀ r, (quadraticMap c)^[m] (h u) = g u
  | 0, g, hg_diff, hg_maps, hg0 => ⟨g, hg_diff, hg_maps, hg0, fun _ _ ↦ rfl⟩
  | m + 1, g, hg_diff, hg_maps, hg0 => by
    rw [Function.iterate_succ_apply'] at hg0
    obtain ⟨g₁, hg₁_diff, hg₁_maps, hg₁0, hg₁_eq⟩ :=
      exists_quadratic_step_lift_ball hpre hc_not hr ((quadraticMap c)^[m] z₀) hg_diff hg_maps hg0
    obtain ⟨h, hh_diff, hh_maps, hh0, hh_eq⟩ :=
      exists_quadratic_iterate_lift_ball hpre hc_not hr m hg₁_diff hg₁_maps hg₁0
    exact ⟨h, hh_diff, hh_maps, hh0, fun u hu ↦ by
      rw [Function.iterate_succ_apply', hh_eq u hu, hg₁_eq u hu]⟩

theorem petal_number {g : ℂ → ℂ} {z₀ : ℂ}
    (htan : Dynamics.IsTangentToIdentityAt g z₀) (hne : ¬ (g =ᶠ[𝓝 z₀] id)) :
    ∃ ν : ℕ, Dynamics.HasParabolicPetalNumber g z₀ ν := by
  have hsub_an : AnalyticAt ℂ (fun z ↦ g z - z) z₀ := htan.analyticAt.fun_sub analyticAt_id
  have hnot_top : analyticOrderAt (fun z ↦ g z - z) z₀ ≠ ⊤ := fun htop ↦
    hne ((analyticOrderAt_eq_top.mp htop).mono fun _ (h : g _ - _ = 0) ↦ sub_eq_zero.mp h)
  obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.mp hnot_top
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ g z - z) z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub_an]
    intro i hi; interval_cases i
    · simp [htan.isFixedPt.eq]
    · rw [iteratedDeriv_one]
      have hd : deriv (fun z ↦ g z - z) z₀ = deriv g z₀ - 1 := by
        simpa only [id_eq] using (htan.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id z₀)).deriv
      rw [hd, htan.deriv_eq_one, sub_self]
  rw [← hk₀] at hle; have hk₀_ge : 2 ≤ k₀ := Nat.cast_le.mp hle
  exact ⟨k₀ - 1, htan, by omega, by rw [← hk₀, show k₀ - 1 + 1 = k₀ by omega]⟩

theorem chart_power {w : ℂ} (hw : w ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    (exp (-(log w / (ν : ℂ)))) ^ ν = w⁻¹ := by
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← exp_nat_mul, show (ν : ℂ) * -(log w / (ν : ℂ)) = -log w by field_simp [hν_ne],
    exp_neg, exp_log hw]

private lemma norm_cexp_neg_div_nat_log {w : ℂ} (hw : w ≠ 0) (ν : ℕ) :
    ‖exp (-(log w / (ν : ℂ)))‖ = ‖w‖ ^ (-(1 / (ν : ℝ))) := by
  rw [norm_exp, show (-(log w / (ν : ℂ))).re = -(Real.log ‖w‖ / (ν : ℝ)) by
    simp [div_natCast_re, log_re], Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  congr 1; ring

private lemma exists_petal_germs_entire {f g : ℂ → ℂ} {z₀ a u : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    (hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1) :
    let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (z₀ + u * w)
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ ball (0 : ℂ) r,
      q w ∈ slitPlane ∧ ‖log (q w)‖ < 1 / (ν : ℝ) ∧ f (z₀ + u * w) - z₀ = u * w * q w ∧
      (w ≠ 0 → ‖(w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1‖ ≤ M * ‖w‖) := by
  intro q
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzu : AnalyticAt ℂ (fun w ↦ z₀ + u * w) 0 := by fun_prop
  let c_germ : ℂ → ℂ := fun w ↦ u ^ ν * g (z₀ + u * w)
  have hc_an : AnalyticAt ℂ c_germ 0 := analyticAt_const.fun_mul (hg.comp_of_eq hzu (by simp))
  have hc0 : c_germ 0 = -(ν : ℂ)⁻¹ := by
    dsimp only [c_germ]; rw [mul_zero, add_zero, hga]
    calc u ^ ν * a = -(ν : ℂ)⁻¹ * ((-(ν : ℂ) * a) * u ^ ν) := by
            rw [← mul_assoc, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hν_ne, one_mul, mul_comm]
      _ = -(ν : ℂ)⁻¹ := by rw [hu_pow, mul_one]
  have hq_eq : ∀ w : ℂ, q w = 1 + w ^ ν * c_germ w := fun w ↦ by dsimp only [q, c_germ]; ring
  have hq_an : AnalyticAt ℂ q 0 :=
    (analyticAt_const.fun_add ((analyticAt_id.fun_pow ν).fun_mul hc_an)).congr
      (Eventually.of_forall fun w ↦ (hq_eq w).symm)
  have hq0 : q 0 = 1 := by rw [hq_eq, zero_pow (by omega), zero_mul, add_zero]
  let S : ℂ → ℂ := fun w ↦ -c_germ w * ∑ j ∈ Finset.range ν, q w ^ j
  have hsum_an : ∀ k : ℕ, AnalyticAt ℂ (fun w ↦ ∑ j ∈ Finset.range k, q w ^ j) 0 := fun k ↦ by
    induction k with
    | zero => simpa using analyticAt_const
    | succ k ih => simpa only [Finset.sum_range_succ] using ih.fun_add (hq_an.fun_pow k)
  have hS_an : AnalyticAt ℂ S 0 := (hc_an.fun_neg).fun_mul (hsum_an ν)
  have hS0 : S 0 = 1 := by
    dsimp only [S]
    simp only [hq0, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hc0,
      neg_neg]
    exact inv_mul_cancel₀ hν_ne
  have hq_pow_S : ∀ w : ℂ, 1 - q w ^ ν = w ^ ν * S w := fun w ↦ by
    have hgeom := geom_sum_mul (q w) ν
    rw [show q w - 1 = w ^ ν * c_germ w by rw [hq_eq]; ring] at hgeom
    calc 1 - q w ^ ν = -((∑ j ∈ Finset.range ν, q w ^ j) * (w ^ ν * c_germ w)) := by
            rw [hgeom]; ring
      _ = w ^ ν * S w := by dsimp only [S]; ring
  let K₀ : ℂ → ℂ := fun w ↦ (S w - q w ^ ν) * (q w ^ ν)⁻¹
  have hK₀_an : AnalyticAt ℂ K₀ 0 :=
    (hS_an.fun_sub (hq_an.fun_pow ν)).fun_mul ((hq_an.fun_pow ν).inv (by simp [hq0]))
  have hK₀_0 : K₀ 0 = 0 := by simp [K₀, hS0, hq0]
  let K : ℂ → ℂ := dslope K₀ 0
  have hlim_log : Tendsto (fun w : ℂ ↦ ‖log (q w)‖) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_clog (hq0 ▸ one_mem_slitPlane)).norm.tendsto.comp hq_an.continuousAt
    simpa only [Function.comp_def, hq0, log_one, norm_zero] using h
  have hzu_tend : Tendsto (fun w ↦ z₀ + u * w) (𝓝 0) (𝓝 z₀) :=
    hzu.continuousAt.tendsto.mono_right (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hzu_tend.eventually hfg).and
      ((hq_an.continuousAt.eventually (isOpen_slitPlane.mem_nhds (hq0 ▸ one_mem_slitPlane))).and
        (((tendsto_order.mp hlim_log).2 (1 / (ν : ℝ)) (by positivity)).and
          ((hK₀_an.dslope 0).continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one ‖K 0‖))))))
  refine ⟨r, ‖K 0‖ + 1, hr, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨hfg_w, hslit, hlog, hK_lt⟩ := hball w hw
  have hfg_w' : f (z₀ + u * w) - (z₀ + u * w) =
      (z₀ + u * w - z₀) ^ (ν + 1) * g (z₀ + u * w) := hfg_w
  have hq_ne : q w ≠ 0 := slitPlane_ne_zero hslit
  refine ⟨hslit, hlog, ?_, fun hw_ne ↦ ?_⟩
  · calc f (z₀ + u * w) - z₀ = u * w + (f (z₀ + u * w) - (z₀ + u * w)) := by ring
      _ = u * w + (u * w) ^ (ν + 1) * g (z₀ + u * w) := by rw [hfg_w', add_sub_cancel_left]
      _ = u * w * q w := by dsimp only [q]; rw [pow_succ', mul_pow]; ring
  · have hden_ne : w ^ ν * q w ^ ν ≠ 0 := mul_ne_zero (pow_ne_zero ν hw_ne) (pow_ne_zero ν hq_ne)
    have hK₀_eq : K₀ w = w * K w := by simpa [K, hK₀_0] using (sub_smul_dslope K₀ 0 w).symm
    have hident : (w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1 = w * K w := by
      rw [← hK₀_eq]; apply mul_left_cancel₀ hden_ne
      have h1 : (w ^ ν * q w ^ ν) * (w ^ ν)⁻¹ = q w ^ ν := by
        rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero ν hw_ne), one_mul]
      calc (w ^ ν * q w ^ ν) * ((w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1)
          = 1 - q w ^ ν - w ^ ν * q w ^ ν := by
              rw [mul_sub, mul_sub, mul_inv_cancel₀ hden_ne, h1, mul_one]
        _ = w ^ ν * (S w - q w ^ ν) := by rw [hq_pow_S w]; ring
        _ = (w ^ ν * q w ^ ν) * K₀ w := by
              dsimp only [K₀]; rw [mul_comm (S w - q w ^ ν), ← mul_assoc, mul_assoc (w ^ ν),
                mul_inv_cancel₀ (pow_ne_zero ν hq_ne), mul_one]
    rw [hident, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg w)

private lemma wMap_exp_mul_of_pow_inv_eq {W FW Q : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hW_re : 0 < W.re) (hFW_re : 0 < FW.re) (hQ_slit : Q ∈ slitPlane)
    (hQ_log : ‖log Q‖ < 1 / (ν : ℝ))
    (hFW_eq : FW = ((exp (-(log W / (ν : ℂ)))) ^ ν * Q ^ ν)⁻¹) :
    exp (-(log FW / (ν : ℂ))) = exp (-(log W / (ν : ℂ))) * Q := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hW_ne : W ≠ 0 := fun h ↦ by simp [h] at hW_re
  have hFW_ne : FW ≠ 0 := fun h ↦ by simp [h] at hFW_re
  have hQ_exp : exp (log Q) = Q := exp_log (slitPlane_ne_zero hQ_slit)
  let α : ℂ := -(log W / (ν : ℂ)) + log Q
  let β : ℂ := -(log FW / (ν : ℂ))
  have h1α : (ν : ℂ) * α = -log W + (ν : ℂ) * log Q := by dsimp only [α]; field_simp [hν_ne]
  have h2β : (ν : ℂ) * β = -log FW := by dsimp only [β]; field_simp [hν_ne]
  have hexp_να : exp ((ν : ℂ) * α) = exp ((ν : ℂ) * β) := by
    rw [h1α, h2β, exp_add, exp_neg, exp_log hW_ne, exp_nat_mul, hQ_exp, exp_neg, exp_log hFW_ne,
      hFW_eq, inv_inv, chart_power hW_ne hν]
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hexp_να
  have hW_arg : |W.arg| < π / 2 := abs_lt.mpr
    ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hW_re), arg_lt_pi_div_two_iff.mpr (Or.inl hW_re)⟩
  have hFW_arg : |FW.arg| < π / 2 := abs_lt.mpr
    ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hFW_re), arg_lt_pi_div_two_iff.mpr (Or.inl hFW_re)⟩
  have hQ_arg : |(ν : ℝ) * Q.arg| < π := by
    have harg_le : |Q.arg| ≤ ‖log Q‖ := by simpa only [log_im] using Complex.abs_im_le_norm (log Q)
    rw [abs_mul, abs_of_pos hν_pos]
    exact ((mul_le_mul_of_nonneg_left harg_le hν_pos.le).trans_lt
      (mul_lt_mul_of_pos_left hQ_log hν_pos)).trans
        (by rw [mul_one_div_cancel hν_pos.ne']; linarith [Real.two_le_pi])
  have hk0 : k = 0 := by
    have him := congrArg im hk; rw [h1α, h2β] at him
    have him' : -W.arg + (ν : ℝ) * Q.arg = -FW.arg + (k : ℝ) * (2 * π) := by
      simpa [log_im, mul_assoc] using him
    have htri1 := abs_add_le (FW.arg - W.arg) ((ν : ℝ) * Q.arg)
    rw [show FW.arg - W.arg + (ν : ℝ) * Q.arg =
      (-W.arg + (ν : ℝ) * Q.arg) - -FW.arg by ring] at htri1
    have hdiff_lt : |(-W.arg + (ν : ℝ) * Q.arg) - -FW.arg| < 2 * π := by
      linarith [abs_sub FW.arg W.arg]
    by_contra hk_ne
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have habs_eq : |(-W.arg + (ν : ℝ) * Q.arg) - -FW.arg| = |(k : ℝ)| * (2 * π) := by
      rw [show (-W.arg + (ν : ℝ) * Q.arg) - -FW.arg =
        (k : ℝ) * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  simp only [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  change exp β = exp (-(log W / (ν : ℂ))) * Q
  rw [← mul_left_cancel₀ hν_ne hk]; dsimp only [α]; rw [exp_add, hQ_exp]

theorem chart_for_root {f g : ℂ → ℂ} {z₀ a : ℂ} {ν : ℕ}
    (hf_ent : Differentiable ℂ f) (hf : Dynamics.HasParabolicPetalNumber f z₀ ν)
    (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    {u : ℂ} (hu_ne : u ≠ 0) (hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1) :
    ∃ (R M_w ε : ℝ) (ι F Φ : ℂ → ℂ),
      ι = (fun W => z₀ + u * exp (-(log W / (ν : ℂ)))) ∧
      0 < R ∧ 0 ≤ M_w ∧ 0 < ε ∧ M_w * R ^ (-ε) < 1 / 2 ∧
      AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re} ∧
      (∀ W : ℂ, 0 < W.re → ‖ι W - z₀‖ = ‖u‖ * ‖W‖ ^ (-ε)) ∧
      (∀ W : ℂ, 0 < W.re → deriv ι W ≠ 0) ∧
      DifferentiableOn ℂ F {W : ℂ | R < W.re} ∧
      (∀ W : ℂ, R < W.re → ‖F W - W - 1‖ ≤ M_w * W.re ^ (-ε)) ∧
      (∀ W : ℂ, R < W.re → ι (F W) = f (ι W)) ∧
      Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re} ∧
      ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2 := by
  have hν : 1 ≤ ν := hf.one_le
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hna_ne : -(ν : ℂ) * a ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hν_ne) (hga ▸ hf.cofactor_ne_zero hg hfg)
  let wMap : ℂ → ℂ := fun W ↦ exp (-(log W / (ν : ℂ)))
  let ι : ℂ → ℂ := fun W ↦ z₀ + u * wMap W
  let Wmap : ℂ → ℂ := fun z ↦ (-(ν : ℂ) * a * (z - z₀) ^ ν)⁻¹
  let F : ℂ → ℂ := fun W ↦ Wmap (f (ι W))
  let ε : ℝ := 1 / (ν : ℝ)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hι_an_pos : AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re} := fun W hW ↦
    analyticAt_const.fun_add (analyticAt_const.fun_mul
      ((((analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hW))).fun_div
        analyticAt_const hν_ne).fun_neg).cexp))
  have hw_pow : ∀ W : ℂ, 0 < W.re → (wMap W) ^ ν = W⁻¹ := fun W hW ↦
    chart_power (fun h ↦ by simp [h] at hW) hν
  have hw_norm : ∀ W : ℂ, 0 < W.re → ‖wMap W‖ = ‖W‖ ^ (-ε) := fun W hW ↦
    norm_cexp_neg_div_nat_log (fun h ↦ by simp [h] at hW) ν
  have hι_norm : ∀ W : ℂ, 0 < W.re → ‖ι W - z₀‖ = ‖u‖ * ‖W‖ ^ (-ε) := fun W hW ↦ by
    rw [show ι W - z₀ = u * wMap W from add_sub_cancel_left z₀ _, norm_mul, hw_norm W hW]
  have hι_deriv_ne : ∀ W : ℂ, 0 < W.re → deriv ι W ≠ 0 := fun W hW ↦ by
    have hW_ne : W ≠ 0 := fun h ↦ by simp [h] at hW
    have hd_exp : HasDerivAt wMap (wMap W * -(W⁻¹ / (ν : ℂ))) W := by
      simpa only [wMap] using
        (((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hW))).div_const
          (ν : ℂ)).fun_neg).cexp
    have hd_ι : HasDerivAt ι (u * (wMap W * -(W⁻¹ / (ν : ℂ)))) W := by
      simpa only [ι, zero_add] using (hasDerivAt_const W z₀).fun_add (hd_exp.const_mul u)
    rw [hd_ι.deriv]
    exact mul_ne_zero hu_ne (mul_ne_zero (exp_ne_zero _)
      (neg_ne_zero.mpr (div_ne_zero (inv_ne_zero hW_ne) hν_ne)))
  obtain ⟨r_w, M_w, hr_w, hMw_nonneg, hw_ball⟩ := exists_petal_germs_entire hν hg hga hfg hu_pow
  have ht_r : Tendsto (fun R : ℝ ↦ R ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε_pos
  have ht_M : Tendsto (fun R : ℝ ↦ M_w * R ^ (-ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht_r.const_mul M_w
  obtain ⟨R₀, hR₀_pos, hR₀_rw, hR₀_ME⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_order.mp ht_r).2 r_w hr_w).and
      ((tendsto_order.mp ht_M).2 (1 / 2) (by norm_num)))).exists
  have hw_mem_ball : ∀ W : ℂ, R₀ < W.re → wMap W ∈ ball (0 : ℂ) r_w := fun W hW ↦ by
    rw [mem_ball, dist_zero_right, hw_norm W (hR₀_pos.trans hW)]
    exact (Real.rpow_le_rpow_of_nonpos hR₀_pos (hW.le.trans (Complex.re_le_norm W))
      (neg_nonpos.mpr hε_pos.le)).trans_lt hR₀_rw
  let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (z₀ + u * w)
  have hFW_eq_wq : ∀ W : ℂ, R₀ < W.re → F W = (wMap W ^ ν * q (wMap W) ^ ν)⁻¹ := fun W hW ↦ by
    obtain ⟨_, _, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    dsimp only [F, Wmap, ι]; rw [hfz_w, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, hu_pow, one_mul]
  have hF_error : ∀ W : ℂ, R₀ < W.re → ‖F W - W - 1‖ ≤ M_w * W.re ^ (-ε) := fun W hW ↦ by
    have hWp : 0 < W.re := hR₀_pos.trans hW
    have h1 := (hw_ball (wMap W) (hw_mem_ball W hW)).2.2.2 (exp_ne_zero _)
    rw [← hFW_eq_wq W hW, hw_pow W hWp, inv_inv, hw_norm W hWp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hWp (Complex.re_le_norm W) (neg_nonpos.mpr hε_pos.le))
      hMw_nonneg)
  have hF_diff : DifferentiableOn ℂ F {W : ℂ | R₀ < W.re} := fun W hW ↦ by
    obtain ⟨hslit_w, _, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    have hfι_an := (hf_ent.analyticAt (ι W)).comp (hι_an_pos W (hR₀_pos.trans hW))
    have hfz_ne : f (ι W) - z₀ ≠ 0 := by
      dsimp only [ι]; rw [hfz_w]
      exact mul_ne_zero (mul_ne_zero hu_ne (exp_ne_zero _)) (slitPlane_ne_zero hslit_w)
    exact ((analyticAt_const.fun_mul ((hfι_an.fun_sub analyticAt_const).fun_pow ν)).inv
      (mul_ne_zero hna_ne (pow_ne_zero ν hfz_ne))).differentiableAt.differentiableWithinAt
  have hι_semiconj : ∀ W : ℂ, R₀ < W.re → ι (F W) = f (ι W) := fun W hW ↦ by
    have herr_half : ‖F W - W - 1‖ ≤ 1 / 2 := (hF_error W hW).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR₀_pos hW.le (neg_nonpos.mpr hε_pos.le))
        hMw_nonneg).trans hR₀_ME.le)
    have hFW_re : 0 < (F W).re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr_half)).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    obtain ⟨hslit, hlog_lt, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    have hexp_eq : wMap (F W) = wMap W * q (wMap W) :=
      wMap_exp_mul_of_pow_inv_eq hν (hR₀_pos.trans hW) hFW_re hslit hlog_lt (hFW_eq_wq W hW)
    calc ι (F W) = z₀ + u * wMap W * q (wMap W) := by dsimp only [ι]; rw [hexp_eq, mul_assoc]
      _ = f (ι W) := by dsimp only [ι]; rw [← hfz_w, add_sub_cancel]
  obtain ⟨R, Φ, hR_gt_R₀, hΦ_coord, _, hΦ_deriv⟩ :=
    Dynamics.exists_isAbelFatouCoordOn_halfPlane hR₀_pos hMw_nonneg hε_pos hF_diff hF_error
  have hR_pos : 0 < R := hR₀_pos.trans hR_gt_R₀
  have hR_ME : M_w * R ^ (-ε) < 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR₀_pos hR_gt_R₀.le (neg_nonpos.mpr hε_pos.le))
      hMw_nonneg).trans_lt hR₀_ME
  exact ⟨R, M_w, ε, ι, F, Φ, rfl, hR_pos, hMw_nonneg, hε_pos, hR_ME, hι_an_pos, hι_norm,
    hι_deriv_ne, hF_diff.mono fun _ hW ↦ hR_gt_R₀.trans hW,
    fun W hW ↦ hF_error W (hR_gt_R₀.trans hW),
    fun W hW ↦ hι_semiconj W (hR_gt_R₀.trans hW),
    hΦ_coord, fun W hW ↦ hΦ_deriv W hW⟩

private lemma norm_deriv_iterate_le_three_of_abelFatou {R : ℝ} {F Φ : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {W : ℂ | R < W.re})
    (hΦ_coord : Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re})
    (hΦ_deriv : ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2)
    {W₀ : ℂ} (hW₀ : R < W₀.re) (N : ℕ) :
    DifferentiableAt ℂ (F^[N]) W₀ ∧ ‖deriv (F^[N]) W₀‖ ≤ 3 := by
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hHR_open : IsOpen HR := isOpen_lt continuous_const Complex.continuous_re
  have hF_iter_diff : DifferentiableAt ℂ (F^[N]) W₀ := by
    induction N with
    | zero => exact differentiableAt_id
    | succ k ih =>
      rw [Function.iterate_succ']
      exact (hF_diff.differentiableAt (hHR_open.mem_nhds (hΦ_coord.mapsTo.iterate k hW₀))).comp
        W₀ ih
  refine ⟨hF_iter_diff, ?_⟩
  let W_N : ℂ := F^[N] W₀
  have hWN_HR : W_N ∈ HR := hΦ_coord.mapsTo.iterate N hW₀
  have hev_Φ : Φ ∘ F^[N] =ᶠ[𝓝 W₀] fun W ↦ Φ W + (N : ℂ) := by
    filter_upwards [hHR_open.mem_nhds hW₀] with W hW using hΦ_coord.iterate_apply hW N
  have hda_Φ0 := (hΦ_coord.analyticOnNhd W₀ hW₀).differentiableAt
  have hda_ΦN := (hΦ_coord.analyticOnNhd W_N hWN_HR).differentiableAt
  have heq_dΦ : deriv Φ W_N * deriv (F^[N]) W₀ = deriv Φ W₀ := by
    rw [← (hda_ΦN.hasDerivAt.comp W₀ hF_iter_diff.hasDerivAt).deriv, hev_Φ.deriv_eq,
      (hda_Φ0.hasDerivAt.add_const (N : ℂ)).deriv]
  have hΦ0_le : ‖deriv Φ W₀‖ ≤ 3 / 2 := by
    have htri := norm_add_le (deriv Φ W₀ - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith [hΦ_deriv W₀ hW₀]
  have hΦN_ge : 1 / 2 ≤ ‖deriv Φ W_N‖ := by
    have htri := norm_add_le (deriv Φ W_N) (1 - deriv Φ W_N)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at htri; linarith [hΦ_deriv W_N hWN_HR]
  have hprod : (1 / 2 : ℝ) * ‖deriv (F^[N]) W₀‖ ≤ 3 / 2 := by
    calc (1 / 2 : ℝ) * ‖deriv (F^[N]) W₀‖
        ≤ ‖deriv Φ W_N‖ * ‖deriv (F^[N]) W₀‖ := mul_le_mul_of_nonneg_right hΦN_ge (norm_nonneg _)
      _ = ‖deriv Φ W₀‖ := by rw [← norm_mul, heq_dΦ]
      _ ≤ 3 / 2 := hΦ0_le
  linarith

theorem chart_deriv_bound {c : ℂ} {A : Set ℂ} {R R_esc : ℝ} {ι F Φ : ℂ → ℂ}
    {m N : ℕ} (hR : 0 < R) (hResc : 0 < R_esc) (hN : 1 ≤ N)
    (hpre : quadraticMap c ⁻¹' A = A) (hmaps : MapsTo (quadraticMap c) A A) (h0_not : (0 : ℂ) ∉ A)
    (hc_not : c ∉ A) (hA_bdd : ∀ w ∈ A, ‖w‖ ≤ R_esc)
    (hι_an : AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re})
    (hF_diff : DifferentiableOn ℂ F {W : ℂ | R < W.re})
    (hΦ_coord : Dynamics.IsAbelFatouCoordOn F Φ {W : ℂ | R < W.re})
    (hΦ_deriv : ∀ W : ℂ, R < W.re → ‖deriv Φ W - 1‖ ≤ 1 / 2)
    (hF_iter_re : ∀ W : ℂ, R < W.re → W.re + (N : ℝ) / 2 ≤ (F^[N] W).re)
    (hι_iter : ∀ W : ℂ, R < W.re → ι (F^[N] W) = (quadraticMap c)^[m * N] (ι W))
    (hι_maps : ∀ W : ℂ, R < W.re → ι W ∈ A) :
    ‖deriv ι ((R + 2 : ℝ) : ℂ)‖ ≤ 12 * R_esc / (N : ℝ) := by
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hHR_open : IsOpen HR := isOpen_lt continuous_const Complex.continuous_re
  let W₀ : ℂ := ((R + 2 : ℝ) : ℂ)
  have hW₀_HR : W₀ ∈ HR := by change R < W₀.re; simp [W₀]
  let W_N : ℂ := F^[N] W₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hball_HR : ball W_N ((N : ℝ) / 2) ⊆ HR := fun W hW ↦ by
    rw [mem_ball, dist_eq_norm] at hW
    have h1 := (abs_lt.mp ((Complex.abs_re_le_norm (W - W_N)).trans_lt hW)).1
    have h2 := hF_iter_re W₀ hW₀_HR
    have hW₀_re : W₀.re = R + 2 := by simp [W₀]
    change R < W.re; simp only [Complex.sub_re] at h1; linarith
  have hι_diff_ball : DifferentiableOn ℂ ι (ball W_N ((N : ℝ) / 2)) := fun W hW ↦
    (hι_an W (hR.trans (hball_HR hW))).differentiableAt.differentiableWithinAt
  obtain ⟨ψ_N, hψN_diff, hψN_maps, hψN_WN, hψN_eq⟩ :=
    exists_quadratic_iterate_lift_ball hpre hc_not (half_pos hN_pos) (m * N) hι_diff_ball
      (fun W hW ↦ hι_maps W (hball_HR hW)) (hι_iter W₀ hW₀_HR)
  obtain ⟨hFN_diff, hderiv_FN_le⟩ :=
    norm_deriv_iterate_le_three_of_abelFatou hF_diff hΦ_coord hΦ_deriv hW₀_HR N
  have hderiv_ψN_le : ‖deriv ψ_N W_N‖ ≤ 4 * R_esc / (N : ℝ) := by
    have hmaps_cb : MapsTo ψ_N (ball W_N ((N : ℝ) / 2))
        (closedBall (ψ_N W_N) (2 * R_esc)) := fun W hW ↦ by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (ψ_N W) (ψ_N W_N), hA_bdd (ψ_N W) (hψN_maps hW),
        hA_bdd (ψ_N W_N) (hψN_WN.symm ▸ hι_maps W₀ hW₀_HR)]
    calc ‖deriv ψ_N W_N‖
        ≤ 2 * R_esc / ((N : ℝ) / 2) :=
          Complex.norm_deriv_le_div_of_mapsTo_ball hψN_diff hmaps_cb (half_pos hN_pos)
      _ = 4 * R_esc / (N : ℝ) := by field_simp [hN_pos.ne']; ring
  have hev_comp : (fun W ↦ (quadraticMap c)^[m * N] (ψ_N (F^[N] W))) =ᶠ[𝓝 W₀]
      fun W ↦ (quadraticMap c)^[m * N] (ι W) := by
    filter_upwards [hHR_open.mem_nhds hW₀_HR,
      hFN_diff.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos hN_pos)))] with W hW hFW
    rw [hψN_eq (F^[N] W) hFW, hι_iter W hW]
  have hda_q := ((differentiable_quadraticMap c).iterate (m * N)) (ι W₀)
  have hda_ψN := hψN_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hN_pos)))
  have hda_ι := (hι_an W₀ (hR.trans hW₀_HR)).differentiableAt
  have hq_deriv_ne : deriv ((quadraticMap c)^[m * N]) (ι W₀) ≠ 0 := by
    rw [Dynamics.deriv_iterate_eq_prod fun _ _ ↦ differentiableAt_quadraticMap c _]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [deriv_quadraticMap]
    exact mul_ne_zero two_ne_zero fun hj0 ↦ h0_not (hj0 ▸ hmaps.iterate j (hι_maps W₀ hW₀_HR))
  have hda_q_WN : HasDerivAt ((quadraticMap c)^[m * N])
      (deriv ((quadraticMap c)^[m * N]) (ι W₀)) (ψ_N (F^[N] W₀)) := by
    rw [show F^[N] W₀ = W_N from rfl, hψN_WN]; exact hda_q.hasDerivAt
  have hchain_L : HasDerivAt (fun W ↦ (quadraticMap c)^[m * N] (ψ_N (F^[N] W)))
      (deriv ((quadraticMap c)^[m * N]) (ι W₀) * (deriv ψ_N W_N * deriv (F^[N]) W₀)) W₀ :=
    hda_q_WN.comp W₀ (hda_ψN.hasDerivAt.comp W₀ hFN_diff.hasDerivAt)
  have hchain_R : HasDerivAt (fun W ↦ (quadraticMap c)^[m * N] (ι W))
      (deriv ((quadraticMap c)^[m * N]) (ι W₀) * deriv ι W₀) W₀ :=
    hda_q.hasDerivAt.comp W₀ hda_ι.hasDerivAt
  have hι_eq : deriv ι W₀ = deriv ψ_N W_N * deriv (F^[N]) W₀ :=
    (mul_left_cancel₀ hq_deriv_ne
      (by rw [← hchain_L.deriv, hev_comp.deriv_eq, hchain_R.deriv])).symm
  calc ‖deriv ι W₀‖ = ‖deriv ψ_N W_N‖ * ‖deriv (F^[N]) W₀‖ := by rw [hι_eq, norm_mul]
    _ ≤ (4 * R_esc / (N : ℝ)) * 3 :=
        mul_le_mul hderiv_ψN_le hderiv_FN_le (norm_nonneg _) (by positivity)
    _ = 12 * R_esc / (N : ℝ) := by ring

end LeanLibrary.QuadraticContact
