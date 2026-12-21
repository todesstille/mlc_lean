module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem iterate_chart {c a u : ℂ} {ν m : ℕ}
    (C : Chart c a u ν m) (hd : ∀ W : ℂ, C.R < W.re → W.re + 1 / 2 ≤ (C.F W).re)
    (n : ℕ) {W : ℂ} (hW : C.R < W.re) :
    W.re + (n : ℝ) / 2 ≤ (C.F^[n] W).re ∧
    C.ι (C.F^[n] W) = (quadraticMap c)^[m * n] (C.ι W) := by
  -- BEGIN PROOF
  induction n with
  | zero => simp
  | succ n ih =>
    have hFn : C.R < (C.F^[n] W).re := C.coord.mapsTo.iterate n hW
    constructor
    · rw [iterate_succ_apply']
      push_cast
      linarith [ih.1, hd _ hFn]
    · rw [iterate_succ_apply', C.semi _ hFn, ih.2, Nat.mul_succ,
        Nat.add_comm (m * n) m, iterate_add_apply]
  -- END PROOF

end LeanLibrary.QuadraticContact
