module

public import LeanLibrary.ComplexDynamics.QuadraticContact.ParameterPolynomial

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem periodic_monic {n : ℕ} (hn : 0 < n) :
    (periodicEquation n).Monic := by
  -- BEGIN PROOF
  have hu : universal.Monic := by
    rw [universal]
    exact Polynomial.monic_X_pow_add_C _ (by decide)
  have hdeg : universal.natDegree = 2 := by
    rw [universal, Polynomial.natDegree_X_pow_add_C]
  have hiter_deg (k : ℕ) : (universal.polyIterate k).natDegree = 2 ^ k := by
    rw [Polynomial.natDegree_polyIterate, hdeg]
  have hiter (k : ℕ) : (universal.polyIterate k).Monic := by
    induction k with
    | zero =>
      rw [Polynomial.polyIterate_zero]
      exact Polynomial.monic_X
    | succ k ih =>
      rw [Polynomial.polyIterate_succ]
      exact hu.comp ih (by rw [hiter_deg]; exact pow_ne_zero _ (by decide))
  rw [periodicEquation]
  apply (hiter n).sub_of_left
  rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree (hiter n).ne_zero, hiter_deg]
  exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne')
  -- END PROOF

end LeanLibrary.QuadraticContact
