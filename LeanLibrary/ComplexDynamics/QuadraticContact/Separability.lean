module

public import LeanLibrary.ComplexDynamics.QuadraticContact.ParameterPolynomial

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem power_separable {d : ℕ} (hd : 1 < d) :
    ((Polynomial.X : Polynomial ℂ) ^ d - Polynomial.X).Separable := by
  -- BEGIN PROOF
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 2 := ⟨d - 2, by omega⟩
  let X : Polynomial ℂ := Polynomial.X
  change (X ^ (k + 2) - X).Separable
  have hfactor : X ^ (k + 2) - X = X * (X ^ (k + 1) - Polynomial.C 1) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, map_one]
    ring
  have hsep : (X ^ (k + 1) - Polynomial.C 1).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) one_ne_zero
  have hcop : IsCoprime X (X ^ (k + 1) - Polynomial.C 1) := by
    refine ⟨X ^ k, -1, ?_⟩
    rw [pow_succ, map_one]
    ring
  rw [hfactor]
  exact Polynomial.separable_X.mul hsep hcop
  -- END PROOF

end LeanLibrary.QuadraticContact
