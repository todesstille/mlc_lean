module

public import LeanLibrary.ComplexDynamics.Beltrami.Hybrid

/-! A Borel inverse coefficient. No change of null sets by the solution is assumed. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped ComplexConjugate
open HybridRigidity
variable {H : ℂ ≃ₜ ℂ} {ν : ℂ → ℂ}

/-- Choose the coefficient on the source plane before pushing it forward.
The equation avoids division at points where the whole differential vanishes. -/
theorem Solution.transport (h : Solution μ p H u v) (d : Data μ k R) :
    ∃ (ν : ℂ → ℂ) (M : ℝ), Measurable ν ∧ Data ν k M ∧
      (∀ z, ‖ν z‖ ≤ (k:ℝ)) ∧ support ν ⊆ H '' closedBall 0 R ∧
      ∀ᵐ z ∂volume, ν (H z) * conj (1 + u z) = -v z := by
  classical
  let hu := h.first.aestronglyMeasurable
  let hv := h.second.aestronglyMeasurable
  let t (z : ℂ) := -hv.mk v z / conj (1 + hu.mk u z)
  have ht : Measurable t := hv.stronglyMeasurable_mk.measurable.neg.div
    (Complex.continuous_conj.measurable.comp ((measurable_const (a:=(1:ℂ))).add hu.stronglyMeasurable_mk.measurable))
  let S := closedBall (0:ℂ) R ∩ {z | ‖t z‖ ≤ (k:ℝ)}
  have hs : MeasurableSet S := measurableSet_closedBall.inter
    (measurableSet_le ht.norm measurable_const)
  let ν := (S.indicator t) ∘ H.symm
  have hm : Measurable ν := (ht.indicator hs).comp H.symm.continuous.measurable
  have hb (z : ℂ) : ‖ν z‖ ≤ (k:ℝ) := by
    by_cases hz : H.symm z ∈ S
    · rw [show ν z = t (H.symm z) from indicator_of_mem hz t]
      exact hz.2
    · rw [show ν z = 0 from indicator_of_notMem hz t,norm_zero]
      exact k.coe_nonneg
  have hsub : support ν ⊆ H '' closedBall 0 R := by
    intro z hz
    have hh : H.symm z ∈ S := support_indicator_subset (show H.symm z ∈ support (S.indicator t) from hz)
    exact ⟨H.symm z,hh.1,H.apply_symm_apply z⟩
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) R).image H.continuous).isBounded.subset_closedBall 0
  refine ⟨ν,M,hm,⟨hm.aestronglyMeasurable,.of_forall hb,.of_forall
    fun _ hz => notMem_support.mp (mt (fun h => hM (hsub h)) hz)⟩,hb,hsub,?_⟩
  filter_upwards [hu.ae_eq_mk,hv.ae_eq_mk,d.bound,d.outside,h.equation] with z h1 h2 h3 h4 h5
  simp only [ν,comp_apply,Homeomorph.symm_apply_apply]
  by_cases hn : 1 + u z = 0
  · simp [hn,h5]
  have ht' : t z = -(μ z * (1 + u z)) / conj (1 + u z) := by simp [t,← h1,← h2,h5]
  by_cases hz : z ∈ closedBall (0:ℂ) R
  · have hs' : z ∈ S := by
      refine ⟨hz,?_⟩
      rw [mem_ofPred_eq,ht',norm_div,norm_neg,norm_mul,Complex.norm_conj,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)]
      exact h3
    rw [indicator_of_mem hs',ht',div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hn),h5]
  · rw [indicator_of_notMem (show z ∉ S from fun h => hz h.1)]
    simp [h5,h4 hz]

/-- A genuinely measurable differential with the chosen coefficient at every point.
The representative can be pulled back without a prior null-set theorem. -/
theorem Solution.borel_parts (h : Solution ν p G a b) (hm : Measurable ν) :
    ∃ c : ℂ → ℂ, let A := fun z => wirtingerPartsCLM (c z) (ν z * c z)
      Measurable A ∧ (fun z => wirtingerPartsCLM (1 + a z) (b z)) =ᵐ[volume] A := by
  let ha := h.first.aestronglyMeasurable
  let c (z : ℂ) := 1 + ha.mk a z
  have hc : Measurable c := measurable_const.add ha.stronglyMeasurable_mk.measurable
  refine ⟨c,?_,?_⟩
  · simpa only [comp_def,wirtingerPartsL_apply,Pi.mul_apply] using (wirtingerPartsL (W:=ℂ)).continuous.measurable.comp (hc.prodMk (hm.mul hc))
  · filter_upwards [ha.ae_eq_mk,h.equation] with z h1 h2
    simp only [c,h2,h1]

theorem cancel_parts {a b m : ℂ} (c : ℂ) (he : m * conj a = -b) :
    let T := (wirtingerPartsCLM c (m*c)).comp (wirtingerPartsCLM a b)
    T 1 + I * T I = 0 := by
  have he' : b = -(m * conj a) := by rw [he,neg_neg]
  simp only [he',ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_eq_mul,
    map_add,map_mul,map_one,Complex.conj_I,map_neg,starRingEnd_self_apply]
  linear_combination (c * (a - conj m * m * a)) * Complex.I_sq

end LeanLibrary.Beltrami
