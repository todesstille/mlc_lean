module

public import LeanLibrary.ComplexDynamics.Tuning.Factor

/-! Uniform continuity on compact sets for the principal changes of coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

theorem uniform_control (hk : k < 1) (R : ℝ) (hK : IsCompact K) (hr : 0 < r) :
    ∃ δ > 0, ∀ {H : ℂ ≃ₜ ℂ} {μ p u v}, Data μ k R → 2 ≤ p → Solution μ p H u v →
      ∀ x ∈ K, ∀ y, ‖y-x‖ < δ → ‖H y-H x‖ < r := by
  obtain ⟨p,q,B,hq,hc,hs⟩ := solution_control hk R
  by_contra! h
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose H μ p' u v hμ hp hH x hx y hy he using fun n => h (d n) (hd n)
  obtain ⟨a,_,φ,hφ,ha⟩ := hK.tendsto_subseq hx
  have hh : Tendsto (fun n => y (φ n) - x (φ n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hy (φ n)).le) (ht.comp hφ.tendsto_atTop))
  have hb : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    simpa [Function.comp_def] using hh.add ha
  have hu (n : ℕ) := hs (hμ (φ n)) (hp (φ n)) (hH (φ n))
  have hl := (controlled_limit hq hu hb).sub (controlled_limit hq hu ha)
  simp only [comp_apply,sub_sub_sub_cancel_right,sub_self] at hl
  have hh' := hl.norm
  rw [norm_zero] at hh'
  obtain ⟨n,hn⟩ := (hh'.eventually (gt_mem_nhds hr)).exists
  exact (he (φ n)).not_gt hn

theorem uniform_inner (hk : k < 1) :
    ∃ ρ > 0, ∀ {H : ℂ ≃ₜ ℂ} {μ p u v}, Data μ k 1 → 2 ≤ p → Solution μ p H u v →
      ball (H 0) ρ ⊆ H '' ball (0:ℂ) 1 := by
  obtain ⟨p,q,B,hq,hc,hs⟩ := solution_control hk 1
  obtain ⟨M,hM⟩ := controlled_bound (p:=p) (R:=1) (B:=B) 1 hq
  obtain ⟨ρ,hρ,hh⟩ := uniform_control hk M (isCompact_closedBall (0:ℂ) M) one_pos
  refine ⟨ρ,hρ,?_⟩
  intro H μ p' u v d hp h z hz
  obtain ⟨ν,_,_,hd,_,hS,_,q',a,b,hq',_,hg⟩ := h.reciprocal d hk hp
  have hi := hM (hs d hp h)
  have he : Data ν k M := ⟨hd.measurable,hd.bound,.of_forall fun _ h' =>
    notMem_support.mp (mt (fun h => hi.image_subset (hS h)) h')⟩
  have hl := hh he hq'.le hg (H 0) (hi (mem_closedBall_self zero_le_one))
    z (by rwa [← dist_eq_norm])
  rw [Homeomorph.symm_apply_apply,sub_zero] at hl
  exact ⟨H.symm z,mem_ball_zero_iff.mpr hl,H.apply_symm_apply z⟩

end LeanLibrary.Tuning
