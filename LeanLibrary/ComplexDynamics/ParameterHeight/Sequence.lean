module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem escape_growth {c z : ℂ} (ha : 2 ≤ ‖z‖) (hc : 2 * ‖c‖ ≤ ‖z‖^2)
    (hs : ∀ w : ℂ, 2 ≤ ‖w‖ → 2*‖c‖ ≤ ‖w‖^2 →
      ‖w‖^2/2 ≤ ‖quadraticMap c w‖ ∧ ‖w‖ ≤ ‖quadraticMap c w‖) (n : ℕ) :
    ‖z‖ ≤ ‖(quadraticMap c)^[n] z‖ ∧
    (‖z‖/2)^((2:ℕ)^n) ≤ ‖(quadraticMap c)^[n] z‖/2 := by
  -- BEGIN PROOF
  induction n with
  | zero => simp
  | succ n ih =>
    let w := (quadraticMap c)^[n] z
    have hc' : 2 * ‖c‖ ≤ ‖w‖ ^ 2 :=
      hc.trans (pow_le_pow_left₀ (norm_nonneg z) ih.1 2)
    obtain ⟨hl, hm⟩ := hs w (ha.trans ih.1) hc'
    rw [iterate_succ_apply']
    refine ⟨ih.1.trans hm, ?_⟩
    calc
      (‖z‖ / 2) ^ ((2 : ℕ) ^ (n + 1)) = ((‖z‖ / 2) ^ ((2 : ℕ) ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      _ ≤ (‖w‖ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) ih.2 2
      _ ≤ ‖quadraticMap c w‖ / 2 := by nlinarith
  -- END PROOF

end LeanLibrary.ParameterHeight
