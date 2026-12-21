module

public import LeanLibrary.ComplexDynamics.FullTurnShadow.Compare

/-! FullTurnShadow — Difference. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnShadow

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.SymmetricDrift

variable {L p x : ℕ → ℂ} {c : ℂ}

theorem difference (m : Model D K k L p) (hD : Deep D K) (hc : ‖c‖ ≤ K)
    (f : Motion D K k L p x c) (hi : i < k)
    (hx : 2*K * ‖deviation D k L x c i‖ ≤ D) :
    ‖deviation D k L x c (i+1) - deviation D k L x c i‖ ≤ loss K * charge D k i := by
  have hk := m.bound
  have hd := hD.unit
  have ha := far m hD hc hi.le hx
  let e := (x (i+1)-x i)-(L (i+1)-L i)-c*(p i/x i)
  have he : ‖e‖ * ‖x i‖^2 ≤ 4*K := (f i hi (by linarith)).trans (by linarith)
  have h₁ := (compare m hD hc hx).2
  rw [show deviation D k L x c (i+1) - deviation D k L x c i =
    c * (p i/x i - (primitive D k (i+1)-primitive D k i)) + e by
      unfold deviation e;ring]
  refine one_step hd (by linarith : 1 ≤ 4*K) hi (hc.trans (by linarith)) ?_ ?_ ?_ he
  · have hb : (arm k i:ℝ) ≤ depth k i := by exact_mod_cast (arm_depth k i).1
    nlinarith [norm_nonneg (x i)]
  · refine (m.phase i hi).trans ?_
    have : 0 < D := by linarith
    gcongr;linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L i) _).trans ((add_le_add h₁ (m.ends i hi)).trans ?_)
  have : 0 < D := by linarith
  have hg := harm_pos hd (arm k i)
  have hh : 0 ≤ (D+(arm k i:ℝ))^2*(k:ℝ)⁻¹ := by positivity
  have : 0 ≤ K := by linarith
  linarith [mul_nonneg this hg,mul_nonneg this hh,mul_nonneg this (show 0 ≤ D by linarith)]

end LeanLibrary.FullTurnShadow
