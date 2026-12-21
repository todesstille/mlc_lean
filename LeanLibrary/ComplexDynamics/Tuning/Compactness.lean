module

public import LeanLibrary.ComplexDynamics.Tuning.MetricDerivative
public import LeanLibrary.ComplexDynamics.Tuning.Weak

/-! Compactness of principal solutions with a fixed coefficient bound and support disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}
variable {B : ℝ} {M : ℕ → ℂ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}

theorem transform_infinity (hp : 1 ≤ p) (hv : MemLp v p volume)
    (hs : support v ⊆ closedBall 0 R) :
    Tendsto (fun z => (id + cauchyTransform v : ℂ → ℂ) z - z) (cobounded ℂ) (𝓝 0) := by
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hv.restrict (closedBall 0 R)).integrable hp)
  rw [indicator_eq_self.mpr hs] at hi
  simpa only [Pi.add_apply,id_eq,add_sub_cancel_left] using hc.tendsto_cauchyTransform_cobounded hi

theorem Ratio.plane (h : Ratio r H) (hr : 0 < r)
    (hp : 2 < p) (ht : p ≠ ∞) (hv : MemLp v p volume) (hs : support v ⊆ closedBall 0 R)
    (he : (H : ℂ → ℂ) = id + cauchyTransform v) : PlaneQC H := by
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'.le⟩
  let u := beurlingLp p hp' ht (hv.toLp v)
  have hu := Lp.memLp u
  have hi : Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0) := by
    rw [he]; exact transform_infinity hp'.le hv hs
  let D := fun z => wirtingerPartsCLM (1 + u z) (v z)
  have hw (V : Opens ℂ) : HasWeakFDerivOn volume V H D := by
    rw [he]
    exact weak_principal hp' ht hv hs (EventuallyEq.refl _ _) V
  have hm : MemLpLoc p univ D := by
    refine memLpLoc_iff.mpr fun K _ hK => ?_
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ((memLp_const (1:ℂ)).add (hu.restrict K)).wirtingerPartsCLM (hv.restrict K)
  have hd := ae_classical hp ht H.continuous (hw ⊤) hm
  let k : ℝ≥0 := ⟨1-min r 1,sub_nonneg.mpr (min_le_right _ _)⟩
  have hk : k < 1 := show 1 - min r 1 < (1:ℝ) from sub_lt_self _ (lt_min hr one_pos)
  have h' : Ratio (min r 1) H := fun x y z hz =>
    h x y z (hz.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
  have hb : ∀ᵐ z ∂volume, ‖v z‖ ≤ (k:ℝ)*‖1+u z‖ := by
    filter_upwards [hd] with z hz
    exact h'.dilatation (lt_min hr one_pos) (min_le_right _ _) hz
      (direct_order H.continuous (direct_at_of_normalized (mem_singleton z)
        H.continuous H.injective hi) hz)
  let μ := fun z => v z/(1+u z)
  have hμ : Data μ k R := by
    refine ⟨(hv.aestronglyMeasurable.aemeasurable.div
      (aemeasurable_const.add hu.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable,?_,.of_forall fun z hz => ?_⟩
    · filter_upwards [hb] with z hz
      by_cases hn : 1+u z = 0
      · simp [μ,hn]
      unfold μ
      rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr hz
    · simp [μ,notMem_support.mp (mt (fun h => hs h) hz)]
  have hh : Solution μ p H u v := by
    refine ⟨H.continuous,hi,hu,hv,hw,?_⟩
    filter_upwards [hb] with z hz
    by_cases hn : 1+u z = 0
    · simp [hn] at hz
      simp [hn,hz]
    exact (div_mul_cancel₀ _ hn).symm
  exact plane_of_solution hh hμ hk hp.le

/-- Compactness does not require the Beltrami coefficients themselves
to converge, even weakly to a prescribed coefficient. -/
theorem principal_compact (hk : k < 1)
    (h : ∀ i, ∃ μ p u v, Data μ k R ∧ 2 ≤ p ∧ Solution μ p (L i) u v) :
    ∃ (s : ℕ → ℕ) (H : ℂ ≃ₜ ℂ), StrictMono s ∧ PlaneQC H ∧
      TendstoLocallyUniformly (fun i z => L (s i) z) H atTop ∧
      Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0) := by
  choose μ e u v hd hp hL using h
  obtain ⟨p,q,B,hp',ht,hq,hc,hs⟩ := solution_control_exponents hk R
  have hn (i) := hs (hd i) (hp i) (hL i)
  obtain ⟨s,w,hs',hw,hS,hf⟩ := compact_transform (M:=fun i => ⇑(L i))
    (lt_trans (by norm_num) hp') ht hq hn
  let F : ℂ → ℂ := id + cauchyTransform w
  have hF : Continuous F := continuous_id.add (continuous_cauchyTransform_of_memLp hq hw hS)
  have hinf := transform_infinity (le_trans (by norm_num) hp'.le) hw hS
  have hlim (z : ℂ) : Tendsto (fun i => L (s i) z) atTop (𝓝 (F z)) :=
    hf.tendsto_comp hF.continuousAt tendsto_const_nhds
  obtain ⟨M,hM⟩ := controlled_bound (p:=p) (R:=R) (B:=B) R hq
  obtain ⟨p',q',B',hq',hc',hs''⟩ := solution_control hk M
  have hi (i) : Beltrami.Controlled p' M B' (L i).symm := by
    obtain ⟨ν,_,_,hν,_,hU,_,m,a,b,hm,_,hg⟩ := (hL i).reciprocal (hd i) hk (hp i)
    have hν' : Data ν k M := ⟨hν.measurable,hν.bound,.of_forall fun _ h' =>
      notMem_support.mp (mt (fun h => (hM (hn i)).image_subset (hU h)) h')⟩
    exact hs'' hν' hm.le hg
  obtain ⟨H,he⟩ := homeo_limit hF hinf (f:=L ∘ s) hlim (fun i => hn (s i)) (fun i => hi (s i)) hq hq'
  refine ⟨s,H,hs',?_,by rw [he]; exact hf,by rw [he]; exact hinf⟩
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  have hC : 1 ≤ (1+(k:ℝ))/(1-k) := (one_le_div (sub_pos.mpr hk')).mpr
    (by linarith [k.coe_nonneg])
  obtain ⟨r,hr,hu⟩ := relative_uniform hC
  refine Ratio.plane (r:=r) ?_ hr hp' ht hw hS he
  rw [he]
  intro x y z hz
  refine le_of_tendsto_of_tendsto ((hlim z).sub (hlim x)).norm
    (((hlim y).sub (hlim x)).norm.div_const 2) (.of_forall fun i => ?_)
  exact (hu (plane_of_solution (hL (s i)) (hd (s i)) hk (hp (s i)))
    (fun _ hb => solution_controlled (hL (s i)) (hd (s i)) hk (hp (s i)) hb) x y z hz).le

end LeanLibrary.Tuning
