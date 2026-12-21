module

public import LeanLibrary.ComplexDynamics.Golusin.Fatou

/-! The sharp two-point estimate with a consistent choice of sign. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

/-- Inou–Shishikura 5.12 in the branch needed for angular estimates. The
positive sign is fixed at a single point of the region. The bound B can
vary pointwise and can be the exact cost from either metric formula. -/
theorem fatou_branch {S : Set ℂ} {B : ℂ → ℝ} {D : ℂ → ℂ}
    (hs : IsPreconnected S) (hg : AnalyticOnNhd ℂ g S) (hf : ContinuousOn f S)
    (hd : ContinuousOn D S) (hD : ∀ z ∈ S, exp (D z) = deriv f z)
    (hB : ∀ z ∈ S, B z < Real.pi) (h : ∀ z ∈ S, derivativeBound g f z (B z))
    (hw : w ∈ S) (ha : 0 < (adjusted g f D w).re) :
    ∀ z ∈ S, ∃ E : ℂ, deriv g z * (f z - z) = exp (D z / 2 + E) ∧ ‖E‖ ≤ B z / 2 := by
  have hc : ContinuousOn (adjusted g f D) S :=
    (hg.deriv.continuousOn.mul (hf.sub continuousOn_id)).div
      (hd.div_const 2).cexp (fun _ _ => exp_ne_zero _)
  intro z hz
  obtain ⟨E,he,hb⟩ := fix_sign (B := fun z => B z / 2) hs hc
    (fun z hz => by specialize hB z hz; linarith)
    (fun z hz => adjusted_sq (h z hz) (hD z hz)) hw ha z hz
  refine ⟨E,?_,hb⟩
  rw [adjusted, eq_div_iff (exp_ne_zero _)] at he
  rw [exp_add, mul_comm _ (exp E), he]

theorem cost_mono {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hr : ρ < 1) :
    cost z 1 ≤ -Real.log (1 - ρ^2) := by
  have hr0 := (norm_nonneg z).trans hz
  simp only [cost, one_pow, div_one, neg_le_neg_iff]
  apply Real.log_le_log
  · exact sub_pos.mpr (by nlinarith)
  · gcongr

theorem derivativeBound_mono {a b : ℝ} (ha : derivativeBound g f z a) (hab : a ≤ b) :
    derivativeBound g f z b := by
  obtain ⟨E,he,hn⟩ := ha
  exact ⟨E,he,hn.trans (by gcongr)⟩

end LeanLibrary.Golusin
