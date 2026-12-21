module

public import LeanLibrary.ComplexDynamics.Beltrami.Inverse
public import LeanLibrary.ComplexDynamics.Beltrami.Modulus
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! Strong stability of the Beltrami source and local uniform stability of the normalized maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

variable {C : ℝ≥0} {ν : ℕ → ℂ → ℂ}

theorem source_stable [Fact (1 ≤ p)] {T : PlaneLp p →L[ℂ] PlaneLp p}
    (ht : p ≠ ∞) (hT : ‖T‖ ≤ C) (hn : k*C < 1)
    (hd : Data μ k R) (hd' : ∀ i, Data (ν i) k R)
    (he : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    {h : PlaneLp p} {g : ℕ → PlaneLp p} (hh : Source T μ μ h)
    (hg : ∀ i, Source T (ν i) (ν i) (g i)) :
    Tendsto g atTop (𝓝 h) := by
  let A (z : ℂ) := 1 + T h z
  let r (n : ℕ) (z : ℂ) := (ν n z - μ z) * A z
  let S := closedBall (0:ℂ) R
  let B := S.indicator A
  have ha : AEStronglyMeasurable A volume :=
    aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _)
  have hB : MemLp B p volume := by
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    rw [show B = S.indicator A from rfl,memLp_indicator_iff_restrict
      measurableSet_closedBall.nullMeasurableSet]
    exact (memLp_const (1:ℂ)).add ((Lp.memLp (T h)).restrict S)
  have hr (n : ℕ) : AEStronglyMeasurable (r n) volume :=
    ((hd' n).measurable.sub hd.measurable).mul ha
  have hu (n : ℕ) : ∀ᵐ z ∂volume, ‖r n z‖ ≤ ((k+k:ℝ≥0):ℝ) * ‖B z‖ := by
    filter_upwards [hd.bound,(hd' n).bound,hd.outside,(hd' n).outside] with z h1 h2 h3 h4
    by_cases hz : z ∈ S
    · simp only [r,B,indicator_of_mem hz,norm_mul,NNReal.coe_add]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h2 h1)) (norm_nonneg _)
    · simp [r,h3 hz,h4 hz,B,hz]
  have hl : Tendsto (fun n => eLpNorm (r n) p volume) atTop (𝓝 0) := by
    have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => r n z) atTop (𝓝 ((0 : ℂ → ℂ) z)) := by
      filter_upwards [he] with z hz
      simpa only [sub_self,zero_mul,Pi.zero_apply,r] using (hz.sub_const (μ z)).mul_const (A z)
    have hle (n : ℕ) : ∀ᵐ z ∂volume, ‖r n z - ((0 : ℂ → ℂ) z)‖ₑ ≤ ↑(k+k) * ‖B z‖ₑ := by
      filter_upwards [hu n] with z hz
      simpa only [Pi.zero_apply,sub_zero,ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal,ofReal_norm] using ENNReal.ofReal_le_ofReal hz
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_ae_tendsto ht (.of_forall hr)
      hB (.of_forall hle) hlim
  have hl' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl).div_const (1-↑(k*C))
  rw [ENNReal.toReal_zero,zero_div] at hl'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl'
  have hb : MemLp (r n) p volume := (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hr n) (hu n) p).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.eLpNorm_lt_top)
  obtain ⟨x,_,hx,hx'⟩ := solve_source T hT hn (hd' n).measurable (hd' n).bound hb
  have hy : Source T (ν n) (r n) (g n - h) := by
    unfold Source
    rw [map_sub]
    filter_upwards [hg n,hh,Lp.coeFn_sub (g n) h,Lp.coeFn_sub (T (g n)) (T h)]
      with z h1 h2 h3 h4
    simp only [h3,h4,Pi.sub_apply,h1,h2,r,A]
    ring
  rw [hx' _ hy]
  exact hx

theorem cutoff_transform {q : ℝ≥0∞} [p.HolderConjugate q] (hq : q < 2)
    (hv : MemLp v p volume) (ho : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0)
    {w : ℂ} {M : ℝ} (hw : w ∈ closedBall (0:ℂ) M) :
    ‖cauchyTransform v w‖ ≤ Real.pi⁻¹ *
      (eLpNorm (truncatedCauchyKernel (R+M)) q volume).toReal * (eLpNorm v p volume).toReal := by
  have he := cutoff_ae ho
  rw [← cauchyTransform_congr_ae he,← eLpNorm_congr_ae he]
  exact norm_cauchyTransform_le hq (hv.ae_eq he.symm) support_indicator_subset hw

theorem uniform_stability (hk : k < 1) (hd : Data μ k R) (hd' : ∀ i, Data (ν i) k R)
    (he : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    {f : ℕ → ℂ → ℂ} (hg : ∀ i, ∃ s a b, 2 ≤ s ∧ Solution (ν i) s (f i) a b)
    {r : ℝ≥0∞} (hr : 2 ≤ r) (hF : Solution μ r F u v) :
    TendstoLocallyUniformly f F atTop := by
  obtain ⟨p,q,C,hp,ht,hq,hc,hn,hB⟩ := beurling_exponent hk
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'.le⟩
  let T := beurlingLp (F:=ℂ) p hp' ht
  have hT : ‖T‖ ≤ C := hB inferInstance
  obtain ⟨h,hh,_,_⟩ := solve_source T hT hn hd.measurable hd.bound (hd.mem p)
  choose g hs _ _ using fun n => solve_source T hT hn
    (hd' n).measurable (hd' n).bound ((hd' n).mem p)
  have hl := source_stable ht hT hn hd hd' he hh hs
  have ha := (principal_of_source hp' ht hq hd h hh).1
  have hb (n : ℕ) := (principal_of_source hp' ht hq (hd' n) (g n) (hs n)).1
  have hem := (solution_unique hk hd hr hp.le hF ha).1
  have hem' (n : ℕ) : (f n : ℂ → ℂ) = id + cauchyTransform (g n : ℂ → ℂ) := by
    obtain ⟨_,_,_,hr',h⟩ := hg n
    exact (solution_unique hk (hd' n) hr' hp.le h (hb n)).1
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun U hU => ?_
  obtain ⟨M,hM⟩ := hU.isBounded.subset_closedBall 0
  let K := Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R+M)) q volume).toReal
  have hl' := (tendsto_iff_norm_sub_tendsto_zero.mp hl).const_mul K
  rw [mul_zero] at hl'
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hl'.eventually (gt_mem_nhds hε)] with n hnε w hw
  rw [dist_comm,dist_eq_norm_sub]
  refine lt_of_le_of_lt ?_ hnε
  have hn' := cutoff_ae ((hb n).decay_source (hd' n))
  have hh' := cutoff_ae (ha.decay_source hd)
  let S := closedBall (0:ℂ) R
  let x := S.indicator (g n : ℂ → ℂ)
  let y := S.indicator (h : ℂ → ℂ)
  have hx : MemLp x p volume := (Lp.memLp (g n)).ae_eq hn'.symm
  have hy : MemLp y p volume := (Lp.memLp h).ae_eq hh'.symm
  have hev : x-y =ᵐ[volume] (g n - h : PlaneLp p) := by
    filter_upwards [hn',hh',Lp.coeFn_sub (g n) h] with z h1 h2 h3
    exact (congrArg₂ (· - ·) h1 h2).trans h3.symm
  have ho : ∀ᵐ z ∂volume, z ∉ S → (x-y) z = 0 :=
    .of_forall fun z hz => by simp [x,y,hz]
  have hu := cutoff_transform hq (hx.sub hy) ho (hM hw)
  rw [cauchyTransform_sub_of_memLp hq hx (show support x ⊆ S from support_indicator_subset)
    hy (show support y ⊆ S from support_indicator_subset),eLpNorm_congr_ae hev,
    cauchyTransform_congr_ae hn',cauchyTransform_congr_ae hh',Pi.sub_apply] at hu
  change _ ≤ K * ‖g n - h‖
  rw [congrFun (hem' n) w,hem,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub,Lp.norm_def]
  exact hu

theorem maps_stable (hk : k < 1) (hd : Data μ k R) (hd' : ∀ i, Data (ν i) k R)
    (he : ∀ᵐ z ∂volume, Tendsto (fun n => ν n z) atTop (𝓝 (μ z)))
    {f : ℕ → ℂ ≃ₜ ℂ} (hg : ∀ i, Regular (ν i) (f i))
    {r : ℝ≥0∞} (hr : 2 ≤ r) (hF : Solution μ r F u v) (w : ℂ) :
    Tendsto (fun n => f n w) atTop (𝓝 (F w)) := by
  refine (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (uniform_stability (f:=fun i => ⇑(f i)) hk hd hd' he ?_ hr hF)
      {w} isCompact_singleton).tendsto_at (mem_singleton w)
  intro i
  obtain ⟨a,b,h⟩ := (hg i).solution (hd' i)
  exact ⟨2,a,b,le_rfl,h⟩

end LeanLibrary.Beltrami
