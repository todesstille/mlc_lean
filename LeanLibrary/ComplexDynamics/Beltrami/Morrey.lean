module

public import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Classical differentiability of continuous supercritical Sobolev maps on the plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open TauCeti.MeasureTheory
variable {p : ℝ≥0∞} {F : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}

private theorem morrey_scale (hp : 2 < p) (ht : p ≠ ∞) {r : ℝ} (hr : 0 < r)
    {x : ℂ} (hd : MemLp D p (volume.restrict (closedBall x (2*r)))) :
    (eLpNorm D p (volume.restrict (closedBall x (2*r)))).toReal *
        r ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) =
      (4 * Real.pi) ^ p.toReal⁻¹ *
        (⨍ y in closedBall x (2*r), ‖D y‖ ^ p.toReal) ^ p.toReal⁻¹ * r := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hpow : (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) = 1 - 2 / p.toReal := by
    have hh : 2 / p ≤ 1 := (ENNReal.div_le_iff hp0.ne' ht).mpr (by simpa using hp.le)
    rw [ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_sub_of_le hh (by simp)]
    simp [ENNReal.toReal_div]
  have ha : 0 ≤ ⨍ y in closedBall x (2*r), ‖D y‖ ^ p.toReal :=
    average_nonneg fun _ => by positivity
  have hv : volume.real (closedBall x (2*r)) = (4 * Real.pi) * r^2 := by
    rw [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity),ENNReal.coe_toReal]
    change (2*r)^2 * Real.pi = _
    ring
  rw [hpow,hd.eLpNorm_eq_integral_rpow_norm hp0.ne' ht,
    ← measure_smul_setAverage _ (isCompact_closedBall _ _).measure_lt_top.ne,
    hv,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (by positivity) ha,Real.mul_rpow (by positivity) (sq_nonneg _),
    ← Real.rpow_natCast_mul hr.le]
  have hr' : r ^ ((2:ℕ) * p.toReal⁻¹ : ℝ) * r ^ (1 - 2 / p.toReal) = r := by
    rw [← Real.rpow_add hr,show ((2:ℕ) * p.toReal⁻¹ : ℝ) + (1 - 2 / p.toReal) = 1 by
      push_cast; ring,Real.rpow_one]
  rw [mul_assoc, mul_assoc, mul_comm ((⨍ y in closedBall x (2*r), ‖D y‖ ^ p.toReal) ^ _),
    ← mul_assoc (r ^ _),hr']
  ring

private theorem morrey_local (hp : 2 < p) (ht : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ},
      Continuous F → HasWeakFDerivOn volume ⊤ F D → MemLpLoc p univ D →
      ∀ x y, x ≠ y →
        dist (F x) (F y) ≤ C *
          (⨍ z in closedBall x (2 * dist x y), ‖D z‖ ^ p.toReal) ^ p.toReal⁻¹ * dist x y := by
  obtain ⟨C,hC,h⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le (F:=ℂ) hp
  refine ⟨C * (4 * Real.pi) ^ p.toReal⁻¹,by positivity,?_⟩
  intro F D hc hw hd x y hxy
  have hm : MemWkpLoc p (↑(⊤ : Opens ℂ) : Set ℂ) 1 F :=
    memWkpLoc_succ_iff_of_isOpen.mpr ⟨hc.continuousOn.memLpLoc,D,hw,memWkpLoc_zero_iff.mpr hd⟩
  have hf := h hm hw (subset_univ (closedBall x (2 * dist x y)))
  rw [preciseRepresentative_eq_self_of_continuous hc.locallyIntegrable hc] at hf
  have hb := memLpLoc_iff.mp hd _ (subset_univ _) (isCompact_closedBall x (2 * dist x y))
  refine hf.trans ?_
  have hl := eLpNorm_mono_measure D (p:=p)
    (Measure.restrict_mono (ball_subset_closedBall (x:=x) (ε:=2 * dist x y)) (le_refl volume))
  have hl' := ENNReal.toReal_mono hb.eLpNorm_ne_top hl
  rw [mul_assoc,← mul_assoc C, mul_assoc C]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl' (by positivity)) hC.le).trans ?_
  rw [morrey_scale hp ht (dist_pos.mpr hxy) hb]
  exact le_of_eq (by ring)

/-- Almost everywhere the weak differential is the actual Fréchet differential.
Use Lebesgue differentiation for a countable dense family of affine corrections. -/
theorem ae_classical (hp : 2 < p) (ht : p ≠ ∞) (hc : Continuous F)
    (hw : HasWeakFDerivOn volume ⊤ F D) (hd : MemLpLoc p univ D) :
    ∀ᵐ x ∂volume, HasFDerivAt F (D x) x := by
  obtain ⟨C,hC,hm⟩ := morrey_local hp ht
  let L := denseSeq (ℂ →L[ℝ] ℂ)
  let A (n : ℕ) := D - fun _ => L n
  have ha (n : ℕ) : MemLpLoc p univ (A n) := hd.sub (memLpLoc_const _)
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hleg (n : ℕ) : LocallyIntegrable (fun z => ‖A n z‖ ^ p.toReal) volume :=
    locallyIntegrable_iff.mpr fun K hK =>
      (memLpLoc_iff.mp (ha n) K (subset_univ _) hK).integrable_norm_rpow hp0.ne' ht
  have hall := ae_all_iff.mpr fun n => Besicovitch.ae_tendsto_average_closedBall volume (hleg n)
  filter_upwards [hall] with x hx
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (denseRange_denseSeq (ℂ →L[ℝ] ℂ)).exists_dist_lt (D x)
    (show 0 < ε / (C+1) by positivity)
  have hn' : C * ‖A n x‖ + ‖A n x‖ < ε := by
    rw [dist_eq_norm_sub,lt_div_iff₀ (by positivity)] at hn
    change ‖A n x‖ * (C + 1) < ε at hn
    linarith
  have hl := (((hx n).rpow_const (p:=p.toReal⁻¹) (Or.inr (by positivity))).const_mul C).add_const
    ‖A n x‖
  rw [Real.rpow_rpow_inv (norm_nonneg _) (ENNReal.toReal_pos hp0.ne' ht).ne'] at hl
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp (hl.eventually (gt_mem_nhds hn'))
  have hlin : HasWeakFDerivOn volume ⊤ (L n) (fun _ => L n) := by
    have he : fderiv ℝ (L n) = fun _ => L n := funext fun _ => (L n).hasFDerivAt.fderiv
    rw [← he]
    exact hasWeakFDerivOn_of_differentiableOn (by
      rw [he]; exact continuousOn_const.locallyIntegrableOn isOpen_univ.measurableSet)
      (fun x _ => (L n).differentiable x)
  filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
  by_cases hxy : x = y
  · simp [hxy]
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  have hlt : dist (2 * dist x y) (0:ℝ) < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    rw [mem_ball,dist_comm] at hy
    linarith
  have hi := hδ' ⟨mem_ball.mpr hlt,show 2 * dist x y ∈ Ioi (0:ℝ) from mul_pos (by norm_num) hpos⟩
  have hf := hm (hc.sub (L n).continuous) (hw.sub hlin) (ha n) x y hxy
  have he : F y - F x - D x (y-x) =
      ((F y - L n y) - (F x - L n x)) - A n x (y-x) := by
    simp only [A,Pi.sub_apply,sub_apply,map_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (show _ ≤ C * (⨍ z in closedBall x (2 * dist x y),
    ‖A n z‖ ^ p.toReal) ^ p.toReal⁻¹ * dist x y from ?_) ((A n x).le_opNorm (y-x))).trans ?_)
  · rw [← dist_eq_norm_sub,dist_comm]
    exact hf
  · rw [← dist_eq_norm_sub,dist_comm y,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hi) hpos.le

end LeanLibrary.Beltrami
