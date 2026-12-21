module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem order_divides_petals {q ν : ℕ} {L A : ℂ}
    (hq : 0 < q) (hL : IsPrimitiveRoot L q) (hA : A ≠ 0)
    (he : L ^ (ν + 1) * A = A * L) :
    q ∣ ν := by
  -- BEGIN PROOF
  apply hL.dvd_of_pow_eq_one ν
  apply mul_right_cancel₀ (mul_ne_zero hA (hL.ne_zero hq.ne'))
  calc
    L ^ ν * (A * L) = L ^ (ν + 1) * A := by rw [pow_succ]; ring
    _ = 1 * (A * L) := by rw [he, one_mul]
  -- END PROOF

end LeanLibrary.QuadraticContact
