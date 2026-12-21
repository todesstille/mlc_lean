module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem escape_radius {H : ℂ → ℂ} {P : Set ℂ} (c : ℂ)
    (hf : P.Finite) (hu : UnboundedSupport H) :
    ∃ (R : ℝ) (y : ℂ), y ∉ P ∧ H y ≠ 0 ∧ ‖y‖ < R ∧ R < ‖quadraticMap c y‖ ∧
      quadraticMap c ⁻¹' closedBall 0 R ⊆ closedBall 0 R := by
  -- BEGIN PROOF
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hf.isBounded
  obtain ⟨y, hy, hHy⟩ := hu (max M (max ‖c‖ 2))
  have hyM : M < ‖y‖ := (le_max_left _ _).trans_lt hy
  have hyb : max ‖c‖ 2 < ‖y‖ := (le_max_right _ _).trans_lt hy
  have hyc : ‖c‖ < ‖y‖ := (le_max_left _ _).trans_lt hyb
  have hy2 : 2 < ‖y‖ := (le_max_right _ _).trans_lt hyb
  have hyP : y ∉ P := by
    intro h
    have hball := mem_ball.mp (hM h)
    rw [dist_zero_right] at hball
    exact hyM.not_gt hball
  let R := (‖y‖ + (‖y‖ ^ 2 - ‖c‖)) / 2
  have hgap : ‖y‖ < ‖y‖ ^ 2 - ‖c‖ := by
    have hypos : 0 < ‖y‖ := (by norm_num : (0 : ℝ) < 2).trans hy2
    have hprod := mul_pos hypos (sub_pos.mpr hy2)
    nlinarith
  have hyR : ‖y‖ < R := by dsimp [R]; linarith
  have hR : R < ‖y‖ ^ 2 - ‖c‖ := by dsimp [R]; linarith
  have hQ (w : ℂ) : ‖w‖ ^ 2 - ‖c‖ ≤ ‖quadraticMap c w‖ := by
    have heq : quadraticMap c w - c = w ^ 2 := by rw [quadraticMap_def, add_sub_cancel_right]
    have h := norm_sub_le (quadraticMap c w) c
    rw [heq, norm_pow] at h
    linarith
  refine ⟨R, y, hyP, hHy, hyR, hR.trans_le (hQ y), ?_⟩
  intro w hw
  have hwQ : ‖quadraticMap c w‖ ≤ R := by simpa only [mem_preimage, mem_closedBall,
    dist_zero_right] using hw
  simp only [mem_closedBall, dist_zero_right]
  by_contra! hwr
  have hsq := pow_lt_pow_left₀ (hyR.trans hwr) (norm_nonneg y) (by decide : 2 ≠ 0)
  linarith [hQ w]
  -- END PROOF

end LeanLibrary.MultiplierRegularity
