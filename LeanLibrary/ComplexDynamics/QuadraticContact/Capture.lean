module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem critical_visits {c a u : ℂ} {ν m : ℕ}
    (C : Chart c a u ν m) {B : Set ℂ}
    (hpre : quadraticMap c ⁻¹' B = B) (hmap : MapsTo (quadraticMap c) B B)
    (hbound : ∀ z ∈ B, ‖z‖ ≤ max ‖c‖ 2) (hsub : C.petal ⊆ B)
    (hiter : ∀ (n : ℕ) (W : ℂ), C.R < W.re →
      W.re + (n : ℝ) / 2 ≤ (C.F^[n] W).re ∧
      C.ι (C.F^[n] W) = (quadraticMap c)^[m * n] (C.ι W)) :
    (0 : ℂ) ∈ B := by
  -- BEGIN PROOF
  by_contra h0
  have hc : c ∉ B := by
    intro hc
    apply h0
    rw [← hpre]
    change quadraticMap c 0 ∈ B
    simpa [quadraticMap_def] using hc
  let L : ℝ := max ‖c‖ 2
  have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  let d : ℝ := ‖deriv C.ι ((C.R + 2 : ℝ) : ℂ)‖
  have hd : 0 < d := norm_pos_iff.mpr (C.regular _ (by
    rw [ofReal_re]
    linarith [C.radius]))
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * L / d)
  have hNpos : 0 < (N : ℝ) := (by positivity : 0 ≤ 12 * L / d).trans_lt hN
  have hN' : 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast hNpos)
  have hderiv : d ≤ 12 * L / (N : ℝ) :=
    chart_deriv_bound C.radius hL hN' hpre hmap h0 hc hbound C.analytic C.diff
      C.coord C.distortion (fun W hW => (hiter N W hW).1) (fun W hW => (hiter N W hW).2)
      (fun W hW => hsub ⟨W, hW, rfl⟩)
  have hlt := (div_lt_iff₀ hd).mp hN
  have hle := (le_div_iff₀ hNpos).mp hderiv
  exact (not_lt_of_ge hle) (by simpa [mul_comm] using hlt)
  -- END PROOF

end LeanLibrary.QuadraticContact
