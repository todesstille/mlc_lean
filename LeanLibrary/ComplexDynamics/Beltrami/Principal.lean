module

public import LeanLibrary.ComplexDynamics.Beltrami.Interpolation
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-! Continuous normalized solutions of the measurable Beltrami equation on the plane.
The homeomorphism assertion is separate from the construction of the weak solution. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F u v : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

/-- Essential bounds are enough. Values on exceptional sets are immaterial. -/
structure Data (μ : ℂ → ℂ) (k : ℝ≥0) (R : ℝ) : Prop where
  measurable : AEStronglyMeasurable μ volume
  bound : ∀ᵐ z ∂volume, ‖μ z‖ ≤ (k:ℝ)
  outside : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → μ z = 0

/-- F = id + o(1) at infinity, ∂F = 1 + u and ∂̄F = v = μ (1+u). -/
structure Solution (μ : ℂ → ℂ) (p : ℝ≥0∞) (F u v : ℂ → ℂ) : Prop where
  continuous : Continuous F
  infinity : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)
  first : MemLp u p volume
  second : MemLp v p volume
  weak : ∀ V : Opens ℂ, HasWeakFDerivOn volume V F
    (fun z => wirtingerPartsCLM (1 + u z) (v z))
  equation : ∀ᵐ z ∂volume, v z = μ z * (1 + u z)

theorem Data.mem (d : Data μ k R) (p : ℝ≥0∞) : MemLp μ p volume := by
  let S := closedBall (0:ℂ) R
  have he : S.indicator μ =ᵐ[volume] μ := by
    filter_upwards [d.outside] with z hz
    by_cases h : z ∈ S
    · exact indicator_of_mem h _
    · exact (indicator_of_notMem h _).trans (hz h).symm
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply MemLp.ae_eq he
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  exact MemLp.of_bound d.measurable.restrict k (ae_restrict_of_ae d.bound)

theorem weak_principal [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞)
    (hv : MemLp v p volume) (hs : support v ⊆ closedBall 0 R)
    (hu : u =ᵐ[volume] beurlingLp p hp ht (hv.toLp v)) (V : Opens ℂ) :
    HasWeakFDerivOn volume V (id + cauchyTransform v)
      (fun z => wirtingerPartsCLM (1 + u z) (v z)) := by
  have h : HasWeakFDerivOn volume V (id : ℂ → ℂ) (fderiv ℝ id) :=
    hasWeakFDerivOn_of_differentiableOn (by
      rw [show fderiv ℝ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℝ ℂ from funext fun _ => fderiv_id]
      exact continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)
      (fun _ _ => differentiableAt_id)
  apply (h.add (hasWeakFDerivOn_cauchyTransform_of_memLp hp ht hv hs V)).congr_ae_deriv
  filter_upwards [ae_restrict_of_ae hu] with z hz
  ext w
  simp only [Pi.add_apply,add_apply,fderiv_id,ContinuousLinearMap.id_apply,
    wirtingerPartsCLM_apply,smul_eq_mul,hz]
  ring

theorem principal_of_source [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp : 1 < p) (ht : p ≠ ∞) (hq : q < 2) (d : Data μ k R)
    (h : PlaneLp p) (he : Source (beurlingLp p hp ht) μ μ h) :
    Solution μ p (id + cauchyTransform (h : ℂ → ℂ)) (beurlingLp p hp ht h) h ∧
      ∀ w : ℂ, 2 * R ≤ ‖w‖ →
        ‖w‖ * ‖cauchyTransform (h : ℂ → ℂ) w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖h z‖ := by
  let S := closedBall (0:ℂ) R
  let v := S.indicator (h : ℂ → ℂ)
  have heq : v =ᵐ[volume] h := by
    filter_upwards [he,d.outside] with z hz h'
    by_cases hm : z ∈ S
    · exact indicator_of_mem hm _
    · simpa only [v,indicator_of_notMem hm,h' hm,zero_mul,zero_add] using hz.symm
  have hv := (Lp.memLp h).ae_eq heq.symm
  have hs : support v ⊆ closedBall 0 R := support_indicator_subset
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : Integrable v := (integrable_indicator_iff measurableSet_closedBall).mpr
    (((Lp.memLp h).restrict S).integrable hp.le)
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  rw [← cauchyTransform_congr_ae heq]
  refine ⟨⟨continuous_id.add (continuous_cauchyTransform_of_memLp hq hv hs),?_,
    Lp.memLp _,Lp.memLp _,?_,?_⟩,?_⟩
  · simpa only [Pi.add_apply,id_eq,add_sub_cancel_left] using hc.tendsto_cauchyTransform_cobounded hi
  · have hb : hv.toLp v = h := Lp.ext (hv.coeFn_toLp.trans heq)
    intro V
    apply (weak_principal (u:=beurlingLp p hp ht h) hp ht hv hs (by rw [hb]) V).congr_ae_deriv
    filter_upwards [heq.restrict] with z hz
    rw [hz]
  · filter_upwards [he] with z hz
    rw [hz, mul_add,mul_one]
  · intro w hw
    rw [← integral_congr_ae (show (fun z => ‖v z‖) =ᵐ[volume] (fun z => ‖h z‖) from
        heq.mono fun _ hz => congrArg norm hz)]
    exact norm_mul_norm_cauchyTransform_le hs hi hw

/-- The supercritical exponent and both operator bounds can be chosen
before the coefficient, the support radius and the inhomogeneous term. -/
theorem principal_exists {k : ℝ≥0} (hk : k < 1) :
    ∃ (p q : ℝ≥0∞) (C : ℝ≥0), 2 < p ∧ p ≠ ∞ ∧ q < 2 ∧ p.HolderConjugate q ∧ k*C < 1 ∧
      ∀ {μ : ℂ → ℂ} {R : ℝ}, Data μ k R →
        ∃ (F u v : ℂ → ℂ), Solution μ p F u v ∧
          (eLpNorm v p volume).toReal ≤ (eLpNorm μ p volume).toReal / (1 - ↑(k*C)) ∧
          (eLpNorm u p volume).toReal ≤ C * (eLpNorm v p volume).toReal ∧
          ∀ w : ℂ, 2 * R ≤ ‖w‖ →
            ‖w‖ * ‖F w - w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖v z‖ := by
  obtain ⟨p,q,C,hp,ht,hq,hc,hn,hB⟩ := beurling_exponent hk
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'.le⟩
  let T := beurlingLp (F:=ℂ) p hp' ht
  have hT : ‖T‖ ≤ C := hB inferInstance
  refine ⟨p,q,C,hp,ht,hq,hc,hn,?_⟩
  intro μ R d
  obtain ⟨h,he,hl,_⟩ := solve_source T hT hn d.measurable d.bound (d.mem p)
  obtain ⟨hs,hi⟩ := principal_of_source hp' ht hq d h he
  refine ⟨_,_,_,hs,hl,T.le_of_opNorm_le hT h,?_⟩
  simpa only [Pi.add_apply,id_eq,add_sub_cancel_left] using hi

end LeanLibrary.Beltrami
