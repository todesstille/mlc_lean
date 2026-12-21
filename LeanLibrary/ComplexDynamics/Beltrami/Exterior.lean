module

public import LeanLibrary.ComplexDynamics.Beltrami.Reconstruction

/-! Derivative normalization at infinity for weak primitives that are holomorphic off a compact set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

theorem deriv_decay (hd : DifferentiableOn ℂ F (closedBall 0 R)ᶜ)
    (ht : Tendsto F (cobounded ℂ) (𝓝 0)) :
    Tendsto (deriv F) (cobounded ℂ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hh := Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)
  rw [← comap_norm_atTop,eventually_comap,eventually_atTop] at hh
  obtain ⟨M,hM⟩ := hh
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop (max R M + 1))] with z hz
  have he (w : ℂ) (hw : w ∈ closedBall z 1) : max R M < ‖w‖ := by
    have hu := norm_le_norm_add_norm_sub w z
    rw [← dist_eq_norm] at hu
    linarith [mem_closedBall.mp hw]
  rw [dist_zero_right]
  refine lt_of_le_of_lt (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (R:=1) (C:=ε/2) zero_lt_one ?_ ?_) (by linarith)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_pos.ne']
    exact hd.mono fun w hw => mt mem_closedBall_zero_iff.mp
      (not_le.mpr ((le_max_left _ _).trans_lt (he w hw)))
  · intro w hw
    simpa only [dist_zero_right] using (hM ‖w‖
      ((le_max_right _ _).trans (he w (sphere_subset_closedBall hw)).le) w rfl).le

/-- A weakly closed form (a dz + b dż) with compactly supported b and
a vanishing at infinity is integrated by the Cauchy transform of b. -/
theorem integrate_closed {c : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (ht : Tendsto a (cobounded ℂ) (𝓝 0)) (hs : support b ⊆ closedBall 0 R)
    (hx : HasWeakLineDerivOn volume ⊤ b c 1)
    (hy : HasWeakConjWirtingerDerivOn volume ⊤ (a + b) c) :
    HasWeakFDerivOn volume ⊤ (cauchyTransform b) (fun z => wirtingerPartsCLM (a z) (b z)) := by
  have hk := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hi : Integrable b := hb.integrable_of_hasCompactSupport hk
  have hm : MemLp b 2 volume := hb.memLp_of_hasCompactSupport hk
  let T := cauchyTransform b
  let g := beurlingL2 ℂ (hm.toLp b)
  let D := fun z => wirtingerPartsCLM (g z) (b z)
  have hw : HasWeakFDerivOn volume ⊤ T D := by
    simpa only [beurlingLp_two] using hasWeakFDerivOn_cauchyTransform_of_memLp
      (p:=2) (by norm_num) (by norm_num) hm hs ⊤
  have h := ((weak_bar hw).weakLineDeriv (hw.hasWeakLineDerivOn 1) hx).sub hy
  rw [sub_self] at h
  let S := closedBall (0:ℂ) R
  let V : Opens ℂ := ⟨Sᶜ,isClosed_closedBall.isOpen_compl⟩
  have he : DifferentiableOn ℂ T V := (differentiableOn_cauchyTransform_compl_tsupport hi).mono
    (compl_subset_compl.mpr (closure_minimal hs isClosed_closedBall))
  have hc : ContinuousOn (fderiv ℝ T) V :=
    ((he.contDiffOn (n:=1) V.isOpen).restrict_scalars ℝ).continuousOn_fderiv_of_isOpen V.isOpen (by simp)
  have heq : D =ᵐ[volume.restrict (V : Set ℂ)] fderiv ℝ T :=
    (hw.mono le_top).ae_eq_fderiv (hc.locallyIntegrableOn V.isOpen.measurableSet)
      (fun z hz => (he.differentiableAt (V.isOpen.mem_nhds hz)).restrictScalars ℝ)
  classical
  let H := S.piecewise (fun z => D z 1) (deriv T) - (a+b)
  have hh : (fun z => D z 1) - (a+b) =ᵐ[volume] H := by
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp heq] with z hz
    by_cases hz' : z ∈ S
    · simp [H,hz']
    · have hdz := he.differentiableAt (V.isOpen.mem_nhds (show z ∈ V from hz'))
      simp only [H,Pi.sub_apply,piecewise_eq_of_notMem _ _ _ hz',hz hz',
        (hdz.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      change 1 * deriv T z - _ = _
      rw [one_mul]
  have hv : EqOn H (deriv T - (a+b)) Sᶜ := fun z hz => by
    simp only [H,Pi.sub_apply,piecewise_eq_of_notMem _ _ _ hz]
  have ht' : Tendsto b (cobounded ℂ) (𝓝 0) := by
    rw [cobounded_eq_cocompact]
    exact tendsto_const_nhds.congr' (Filter.mem_of_superset
      (isCompact_closedBall (0:ℂ) R).compl_mem_cocompact fun z hz =>
        (notMem_support.mp (mt (@hs z) hz)).symm)
  have hl := (deriv_decay he (hk.tendsto_cauchyTransform_cobounded hi)).sub (ht.add ht')
  rw [zero_add,sub_zero] at hl
  have hv' : H =ᵐ[volume] 0 := weak_liouville (h.congr_ae hh.restrict) (isCompact_closedBall 0 R)
    (((he.deriv V.isOpen).continuousOn.sub (ha.add hb).continuousOn).congr hv)
    (hl.congr' (by
      rw [cobounded_eq_cocompact]
      exact Filter.mem_of_superset (isCompact_closedBall (0:ℂ) R).compl_mem_cocompact fun z hz => (hv hz).symm))
  apply hw.congr_ae_deriv
  filter_upwards [(hh.trans hv').restrict] with z hz
  have hh' : g z = a z := by
    simpa only [Pi.sub_apply,D,wirtingerPartsCLM_apply,one_smul,map_one,Pi.add_apply,Pi.zero_apply,
      sub_eq_zero,add_left_inj] using hz
  exact congrArg (fun w => wirtingerPartsCLM w (b z)) hh'

end LeanLibrary.Beltrami
