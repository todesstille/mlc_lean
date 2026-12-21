module

public import LeanLibrary.ComplexDynamics.Beltrami.Principal
import TauCeti.MeasureTheory.Function.Lp.Translation

/-! Uniform continuity on compact sets by translation of the truncated Cauchy kernel. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped Convolution

theorem kernel_difference (hq : q < 2) [p.HolderConjugate q]
    (hv : MemLp v p volume) (hs : support v ⊆ closedBall 0 R)
    {w z : ℂ} {M : ℝ} (hw : w ∈ closedBall (0:ℂ) M) (hz : z ∈ closedBall (0:ℂ) M) :
    let K := truncatedCauchyKernel (R+M)
    ‖cauchyTransform v z - cauchyTransform v w‖ ≤
      Real.pi⁻¹ * (eLpNorm (fun t => K (t + (z-w)) - K t) q volume).toReal *
        (eLpNorm v p volume).toReal := by
  intro K
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ
  let A (t : ℂ) := K (t + (z-w)) - K t
  have he : cauchyTransform v z - cauchyTransform v w =
      (Real.pi : ℂ)⁻¹ • (A ⋆[L, volume] v) w := by
    rw [cauchyTransform_eq_truncatedCauchyKernel_convolution hs hz,
      cauchyTransform_eq_truncatedCauchyKernel_convolution hs hw,← smul_sub]
    congr 1
    have hc := ConvolutionExists.of_memLp_memLp L (memLp_truncatedCauchyKernel hq (R+M)) hv
    simp only [convolution_def]
    rw [← integral_add_right_eq_self (fun t => L (K t) (v (z-t))) (z-w),
      ← integral_sub ((hc z).integrable.comp_add_right (z-w)) (hc w).integrable]
    apply integral_congr_ae
    refine .of_forall fun t => ?_
    simp only [A,K,map_sub,sub_apply,show z - (t + (z-w)) = w-t by ring]
  have hk : MemLp K q volume := memLp_truncatedCauchyKernel hq _
  have hm : MemLp A q volume := by
    have ht : MemLp (fun t => K (t+(z-w))) q volume :=
      hk.comp_measurePreserving (measurePreserving_add_right volume _)
    exact ht.sub hk
  have hi := eNorm_convolution_le (q:=p) (p:=q) L hm.aestronglyMeasurable hv.aestronglyMeasurable w
  have hi' := hi.trans (mul_le_mul_left (mul_le_mul_left
    (show ‖L‖ₑ ≤ 1 from ContinuousLinearMap.opENorm_lsmul_le) _) _)
  rw [one_mul] at hi'
  have hf := ENNReal.mul_lt_top hm.eLpNorm_lt_top hv.eLpNorm_lt_top
  rw [he,norm_pi_inv_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [toReal_eNorm,ENNReal.toReal_mul] using ENNReal.toReal_mono hf.ne hi'

/-- Control data for normalized charts. The radius is in the domain plane. -/
def Controlled (p : ℝ≥0∞) (R B : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ v : ℂ → ℂ, MemLp v p volume ∧ support v ⊆ closedBall 0 R ∧
    (eLpNorm v p volume).toReal ≤ B ∧ F = id + cauchyTransform v

theorem controlled_bound {B : ℝ} (M : ℝ) (hq : q < 2) [p.HolderConjugate q] :
    ∃ L : ℝ, ∀ {F}, Controlled p R B F → MapsTo F (closedBall 0 M) (closedBall 0 L) := by
  refine ⟨M + Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R+M)) q volume).toReal * B,?_⟩
  rintro _ ⟨v,hv,hs,hb,rfl⟩ z hz
  exact mem_closedBall_zero_iff.mpr ((norm_add_le z _).trans (add_le_add
    (mem_closedBall_zero_iff.mp hz) ((norm_cauchyTransform_le hq hv hs hz).trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))))

theorem controlled_limit {B : ℝ} {w : ℂ} {z : ℕ → ℂ} {f : ℕ → ℂ → ℂ}
    (hq : q < 2) [p.HolderConjugate q] (hf : ∀ n, Controlled p R B (f n))
    (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => f n (z n) - f n w) atTop (𝓝 0) := by
  let M := ‖w‖ + 1
  let K := truncatedCauchyKernel (R+M)
  have he : Tendsto (fun n => z n - w) atTop (𝓝 0) := by simpa using hz.sub_const w
  have ht := ((memLp_truncatedCauchyKernel hq (R+M)).tendsto_eLpNorm_comp_add_sub
    (ENNReal.HolderTriple.le q p 1) (hq.trans_le le_top).ne).comp he
  have hl := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_mul
    Real.pi⁻¹).mul_const B
  rw [ENNReal.toReal_zero,mul_zero,zero_mul] at hl
  have h := he.norm.add hl
  rw [norm_zero,zero_add] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h)
  have hw : w ∈ ball (0:ℂ) M := mem_ball_zero_iff.mpr (by unfold M; linarith)
  filter_upwards [hz.eventually (isOpen_ball.mem_nhds hw)] with n hn
  obtain ⟨v,hv,hs,hb,hf'⟩ := hf n
  simp only [hf',Pi.add_apply,id_eq,comp_apply]
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((kernel_difference hq hv hs
    (ball_subset_closedBall hw) (ball_subset_closedBall hn)).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))))

end LeanLibrary.Beltrami
