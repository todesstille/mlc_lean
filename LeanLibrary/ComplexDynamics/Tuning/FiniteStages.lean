module

public import LeanLibrary.ComplexDynamics.Tuning.MaskedFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Finite pullbacks and convergence to the invariant structure. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}


theorem smooth_power (h : ContDiff ℝ 1 g) (n : ℕ) : ContDiff ℝ 1 (g^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp h

/-- Pullback of the standard structure through an actual finite return.
The identity holds even at critical points. -/
theorem stage_parts (h : ContDiff ℝ 1 g) (hs : SinglePass g (second g))
    (hb : ∀ z, ‖second g z‖ ≤ (k:ℝ) * ‖first g z‖) (n : ℕ) (z : ℂ) :
    (second (g^[n]) z = stage g (first g) (second g) n z * first (g^[n]) z) ∧
      (∀ j, n = j+1 → first (g^[n]) z = first g z * first (g^[j]) (g z)) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_,by simp⟩
    rw [show stage g (first g) (second g) 0 z = 0 from rfl,zero_mul]
    exact second_zero (differentiableAt_id (𝕜:=ℂ))
  | succ n ih =>
    let m := stage g (first g) (second g) n (g z)
    let r := stage g (first g) (second g) (n+1) z
    have hzero : m * conj (second g z) = 0 := by
      by_cases hz : second g z = 0
      · simp [hz]
      · exact mul_eq_zero_of_left (stage_zero (hs z hz) n) _
    have hr : second g z + m * conj (first g z) =
        r * (first g z + m * conj (second g z)) := by
      rw [hzero,add_zero]
      by_cases ha : first g z = 0
      · have hb' : second g z = 0 := norm_le_zero_iff.mp (by simpa [ha] using hb z)
        simp [ha,hb']
      exact (div_mul_cancel₀ _ ha).symm
    let l := (first g z + m * conj (second g z)) * first (g^[n]) (g z)
    have he : wirtingerPartsCLM (first (g^[n+1]) z) (second (g^[n+1]) z) =
        wirtingerPartsCLM l (r * l) := by
      refine (fderiv_eq_wirtingerPartsCLM (g^[n+1]) z).symm.trans ?_
      rw [iterate_succ,fderiv_comp z
        ((smooth_power h n).differentiable one_ne_zero _) (h.differentiable one_ne_zero _),
        fderiv_eq_wirtingerPartsCLM,fderiv_eq_wirtingerPartsCLM]
      change (wirtingerPartsCLM (first (g^[n]) (g z)) (second (g^[n]) (g z))).comp
        (wirtingerPartsCLM (first g z) (second g z)) = _
      rw [(ih _).1]
      dsimp only [l]
      rw [← mul_assoc r,← hr]
      ext1 w
      dsimp only [m]
      simp only [ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_eq_mul,
        map_add,map_mul,starRingEnd_self_apply]
      ring
    obtain ⟨hl,hr'⟩ := wirtingerPartsCLM_inj.mp he
    refine ⟨by rw [hl,hr'],?_⟩
    intro j hj
    obtain rfl := Nat.succ.inj hj
    rw [hl]
    dsimp only [l]
    rw [hzero,add_zero]

theorem stage_structure (h : ContDiff ℝ 1 g) (hs : SinglePass g (second g))
    (hb : ∀ z, ‖second g z‖ ≤ (k:ℝ) * ‖first g z‖) (n : ℕ) (z : ℂ) :
    second (g^[n]) z = stage g (first g) (second g) n z * first (g^[n]) z :=
  (stage_parts h hs hb n z).1

/-- At every point the finite structures eventually equal the given invariant
one. The zero convention must be checked along critical orbits. -/
theorem stage_limit (hs : SinglePass g (second g))
    (hi : Invariant g (first g) (second g) μ)
    (hz : ∀ z, (∀ n : ℕ, second g (g^[n] z) = 0) → μ z = 0)
    (hc : ∀ z, first g z = 0 → ∀ n : ℕ, second g (g^[n] z) = 0)
    (z : ℂ) : Tendsto (fun n => stage g (first g) (second g) n z) atTop (𝓝 (μ z)) := by
  apply tendsto_const_nhds.congr'
  by_cases hn : ∀ n : ℕ, second g (g^[n] z) = 0
  · exact .of_forall fun n => (hz z hn).trans (stage_zero hn n).symm
  push Not at hn
  obtain ⟨i,hi'⟩ := hn
  suffices ∀ n : ℕ, i < n → μ z = stage g (first g) (second g) n z from
    (eventually_gt_atTop i).mono this
  induction i generalizing z with
  | zero =>
    rintro (_|n) h
    · omega
    have ha : first g z ≠ 0 := fun h => hi' (hc z h 0)
    have he := hi z
    rw [hz _ (hs z hi'),zero_mul,zero_mul,add_zero,add_zero] at he
    rw [stage_succ,stage_zero (hs z hi'),zero_mul,add_zero,eq_div_iff ha,← he]
  | succ i ih =>
    rintro (_|n) h
    · omega
    have ha : first g z ≠ 0 := fun hh => hi' (hc z hh (i+1))
    have hb : second g z = 0 := by_contra fun hh => hi' (hs z hh i)
    rw [stage_succ,← ih (g z) hi' n (by omega),eq_div_iff ha,hi]
    simp [hb]

theorem resolved_stages (hg : ContDiff ℝ 1 g) (hs : SinglePass g (second g))
    (h : Piecewise g (first g) (second g) k) (hk : k < 1)
    (ho : ∀ z ∉ closedBall (0:ℂ) R, ∀ n : ℕ, second g (g^[n] z) = 0)
    (hi : Invariant g (first g) (second g) μ)
    (hz : ∀ z, (∀ n : ℕ, second g (g^[n] z) = 0) → μ z = 0)
    (hc : ∀ z, first g z = 0 → ∀ n : ℕ, second g (g^[n] z) = 0)
    (hd : Data μ k R) (hp : 2 ≤ p) (hH : Solution μ p H u v) :
    ∃ M : ℕ → ℂ ≃ₜ ℂ, TendstoLocallyUniformly (fun n => ⇑(M n)) H atTop ∧
      ∀ n, Resolved (g^[n]) (M n) ∧ ∃ ν q a b, Data ν k R ∧ 2 ≤ q ∧ Solution ν q (M n) a b := by
  let ν := stage g (first g) (second g)
  have dn (n : ℕ) : Data (ν n) k R :=
    ⟨(stage_measurable h.continuous.measurable h.first h.second n).aestronglyMeasurable,
      .of_forall (hs.bound h.bound n),.of_forall fun z hn => stage_zero (ho z hn) n⟩
  obtain ⟨q,_,_,hq,_,_,_,_,hr⟩ := measurable_riemann_mapping hk
  choose M a b hm _ using fun n => hr (dn n)
  refine ⟨M,uniform_stability hk hd dn (.of_forall (stage_limit hs hi hz hc))
    (fun n => ⟨_,_,_,hq.le,hm n⟩) hp hH, fun n => ⟨?_,_,_,_,_,dn n,hq.le,hm n⟩⟩
  exact resolved_of_solution (smooth_power hg n) (stage_structure hg hs h.bound n)
    (hm n) hq.le hk (dn n)

theorem analytic_limit {A : ℕ → ℂ → ℂ} {M : ℝ} (ho : IsOpen S)
    (ha : ∀ n, DifferentiableOn ℂ (A n) S) (hb : ∀ n, ∀ t ∈ S, ‖A n t‖ ≤ M)
    (hl : ∀ t ∈ S, Tendsto (fun n => A n t) atTop (𝓝 (f t))) :
    DifferentiableOn ℂ f S := by
  suffices TendstoLocallyUniformlyOn A f atTop S from this.differentiableOn (.of_forall ha) ho
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he t ht
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho t ht
  have hn := hi (mem_ball_self hr)
  have he' : 0 < ε/3 := by positivity
  have hsmall : ∀ᶠ z in 𝓝 t, (M+M)/r * dist z t < ε/3 :=
    (show ContinuousAt (fun z => (M+M)/r * dist z t) t by fun_prop).eventually
      (gt_mem_nhds (by simpa using he'))
  have hbound (n) (z) (hz : z ∈ ball t r) :
      dist (A n z) (A n t) ≤ (M+M)/r * dist z t := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((ha n).mono hi) (fun w hw => ?_) hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hb n _ (hi hw)) (hb n _ hn))
  refine ⟨ball t r ∩ {z | (M+M)/r * dist z t < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds _ hr) hsmall),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hl t ht) (ε/3) he'] with n h
  rintro z ⟨hz,hz'⟩
  have h₁ := le_of_tendsto ((hl z (hi hz)).dist (hl t ht))
    (.of_forall fun i => hbound i z hz)
  have h₂ := hbound n z hz
  change (M+M)/r * dist z t < ε/3 at hz'
  linarith [dist_triangle (f z) (f t) (A n z),dist_triangle (A n z) (A n t) (f t),
    dist_comm (f t) (A n z)]

end Variation

end LeanLibrary.Tuning
