module

public import LeanLibrary.ComplexDynamics.Beltrami.Principal
public import TauCeti.Analysis.Complex.Wirtinger.Weyl
public import Mathlib.Analysis.Complex.Liouville

/-! Recovery of the principal normalization from a weak equation, including at the L² endpoint. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

theorem weak_liouville (h : HasWeakConjWirtingerDerivOn volume ⊤ F 0)
    {S : Set ℂ} (hs : IsCompact S) (hc : ContinuousOn F Sᶜ)
    (ht : Tendsto F (cobounded ℂ) (𝓝 0)) : F =ᵐ[volume] 0 := by
  obtain ⟨g,hg,he⟩ := h.exists_differentiableOn_ae_eq
  have hd : Differentiable ℂ g := differentiableOn_univ.mp hg
  rw [Opens.coe_top,Measure.restrict_univ] at he
  have ho := hs.isClosed.isOpen_compl
  have hm := Measure.eqOn_of_ae_eq he.restrict hc hd.continuous.continuousOn
    (by rw [ho.interior_eq]; exact subset_closure)
  have ht' : Tendsto g (cocompact ℂ) (𝓝 0) := by
    rw [cobounded_eq_cocompact] at ht
    exact ht.congr' (Filter.mem_of_superset hs.compl_mem_cocompact fun _ hz => hm hz)
  rw [hd.eq_const_of_tendsto_cocompact ht'] at he
  exact he

theorem weak_bar {V : Opens ℂ}
    (h : HasWeakFDerivOn volume V F (fun z => wirtingerPartsCLM (a z) (b z))) :
    HasWeakConjWirtingerDerivOn volume V F b := by
  apply h.hasWeakConjWirtingerDerivOn.congr_ae_deriv
  refine .of_forall fun z => ?_
  simp only [wirtingerPartsCLM_apply,smul_eq_mul,one_mul,map_one,Complex.conj_I,
    mul_add,← mul_assoc,I_mul_I,mul_neg,neg_one_mul]
  ring

theorem cutoff_ae (hv : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0) :
    (closedBall (0:ℂ) R).indicator v =ᵐ[volume] v := by
  filter_upwards [hv] with z hz
  by_cases h : z ∈ closedBall (0:ℂ) R
  · exact indicator_of_mem h _
  · exact (indicator_of_notMem h _).trans (hz h).symm

theorem reconstruct (hc : Continuous F)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0))
    (hw : HasWeakFDerivOn volume ⊤ F (fun z => wirtingerPartsCLM (1 + u z) (v z)))
    (hv : MemLp v 2 volume) (ho : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0) :
    F =ᵐ[volume] id + cauchyTransform v ∧ u =ᵐ[volume] beurlingL2 ℂ (hv.toLp v) := by
  let w := (closedBall (0:ℂ) R).indicator v
  have he : w =ᵐ[volume] v := cutoff_ae ho
  have hL : MemLp w 2 volume := hv.ae_eq he.symm
  have hs : support w ⊆ closedBall 0 R := support_indicator_subset
  have : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : Integrable w := (integrable_indicator_iff measurableSet_closedBall).mpr
    ((hv.restrict _).integrable (by norm_num))
  have hk := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  let a := beurlingL2 ℂ (hv.toLp v)
  have hW : HasWeakFDerivOn volume ⊤ (id + cauchyTransform w)
      (fun z => wirtingerPartsCLM (1 + a z) (v z)) := by
    have hu : (a : ℂ → ℂ) =ᵐ[volume] beurlingLp 2 (by norm_num) (by norm_num) (hL.toLp w) := by
      rw [beurlingLp_two, MemLp.toLp_congr hL hv he]
    apply (weak_principal (by norm_num) (by norm_num) hL hs hu ⊤).congr_ae_deriv
    filter_upwards [he.restrict] with z hz
    rw [hz]
  have hb := (weak_bar hw).sub (weak_bar hW)
  rw [sub_self] at hb
  have hc' := hc.continuousOn.sub (continuousOn_id.add
    (differentiableOn_cauchyTransform_compl_tsupport hi).continuousOn)
  have hz := weak_liouville hb hk.isCompact hc' (by
    have hh := ht.sub (hk.tendsto_cauchyTransform_cobounded hi)
    rw [sub_zero] at hh
    exact hh.congr' (.of_forall fun z => by simp [sub_add_eq_sub_sub]))
  have hF : F =ᵐ[volume] id + cauchyTransform w := hz.mono fun _ h => sub_eq_zero.mp h
  have ha := (hw.congr_ae hF.restrict).ae_eq hW
  rw [Opens.coe_top,Measure.restrict_univ] at ha
  refine ⟨by rwa [← cauchyTransform_congr_ae he],?_⟩
  filter_upwards [ha] with z hz'
  have hh := DFunLike.congr_fun hz' 1
  simpa only [wirtingerPartsCLM_apply,map_one,one_smul,add_left_inj,add_right_inj] using hh

theorem Solution.decay_source (d : Data μ k R) (h : Solution μ p F u v) :
    ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0 := by
  filter_upwards [d.outside,h.equation] with z hz he using fun h' => by rw [he,hz h',zero_mul]

theorem Solution.source_two (hp : 2 ≤ p) (d : Data μ k R) (h : Solution μ p F u v) :
    MemLp v 2 volume := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply MemLp.ae_eq (cutoff_ae (h.decay_source d))
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  exact (h.second.restrict _).mono_exponent hp

theorem Solution.representation (hp : 2 ≤ p) (d : Data μ k R) (h : Solution μ p F u v) :
    F =ᵐ[volume] id + cauchyTransform v ∧
    u =ᵐ[volume] beurlingL2 ℂ ((h.source_two hp d).toLp v) ∧
    Source (beurlingL2 ℂ) μ μ ((h.source_two hp d).toLp v) := by
  have hv := h.source_two hp d
  obtain ⟨he,ha⟩ := reconstruct h.continuous h.infinity (h.weak ⊤) hv (h.decay_source d)
  refine ⟨he,ha,?_⟩
  filter_upwards [ha,h.equation,hv.coeFn_toLp] with z hz hz' h'
  rw [h',hz',hz,mul_add,mul_one]

/-- Uniqueness does not require the two exponents to coincide, and includes p = 2. -/
theorem solution_unique (hk : k < 1) (d : Data μ k R)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (h : Solution μ p F u v) (g : Solution μ q G a b) :
    F = G ∧ u =ᵐ[volume] a ∧ v =ᵐ[volume] b := by
  obtain ⟨hF,hu,hv⟩ := h.representation hp d
  obtain ⟨hG,ha,hb⟩ := g.representation hq d
  obtain ⟨w,_,_,hw⟩ := solve_source (beurlingL2 ℂ) (C:=1) (by simpa using
    (norm_beurlingL2_le (F:=ℂ))) (by simpa using hk : k*1 < 1) d.measurable d.bound (d.mem 2)
  have he := (hw _ hv).trans (hw _ hb).symm
  rw [he] at hu
  have he' : v =ᵐ[volume] b := by
    have hh := (h.source_two hp d).coeFn_toLp
    rw [he] at hh
    exact hh.symm.trans (g.source_two hq d).coeFn_toLp
  rw [cauchyTransform_congr_ae he'] at hF
  exact ⟨(h.continuous.ae_eq_iff_eq volume g.continuous).mp (hF.trans hG.symm),hu.trans ha.symm,he'⟩

end LeanLibrary.Beltrami
