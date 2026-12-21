module

public import LeanLibrary.ComplexDynamics.QuadraticContact.ParameterPolynomial

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem specialize_equation (c : ℂ) (n : ℕ) :
    (periodicEquation n).map (Polynomial.evalRingHom c) = specialized c n := by
  -- BEGIN PROOF
  have hbase : universal.map (Polynomial.evalRingHom c) = quadraticPoly c := by
    simp [universal, quadraticPoly_def]
  have hiter (k : ℕ) :
      (universal.polyIterate k).map (Polynomial.evalRingHom c) =
        (quadraticPoly c).polyIterate k := by
    induction k with
    | zero => simp only [Polynomial.polyIterate_zero, Polynomial.map_X]
    | succ k ih =>
      rw [Polynomial.polyIterate_succ, Polynomial.polyIterate_succ, Polynomial.map_comp, hbase, ih]
  rw [periodicEquation, specialized, Polynomial.map_sub, hiter, Polynomial.map_X]
  -- END PROOF

end LeanLibrary.QuadraticContact
