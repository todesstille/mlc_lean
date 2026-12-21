module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem order_of_drop {d q : ℕ} {u : ℂ} (hd : 0 < d) (hq : 0 < q)
    (he : u ^ q = 1) (h : ∀ r : ℕ, 0 < r → r ∣ q → u ^ r = 1 → d*r = d*q) :
    IsPrimitiveRoot u q := by
  -- BEGIN PROOF
  have hdiv : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one he
  have hr : 0 < orderOf u := Nat.pos_of_dvd_of_pos hdiv hq
  have heq : orderOf u = q :=
    Nat.eq_of_mul_eq_mul_left hd (h (orderOf u) hr hdiv (pow_orderOf_eq_one u))
  exact heq ▸ IsPrimitiveRoot.orderOf u
  -- END PROOF

end LeanLibrary.BoundaryExtension
