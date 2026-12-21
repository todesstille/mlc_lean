module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem time_mod_product {p q k l : ℕ}
    (hp : 0 < p) (hq : 0 < q) (h₁ : k % p = l % p)
    (h₂ : (k / p) % q = (l / p) % q) :
    k % (p * q) = l % (p * q) := by
  -- BEGIN PROOF
  have hquot : k / p ≡ l / p [MOD q] := h₂
  have hsum := (hquot.mul_left' p).add_left (k % p)
  have hright : k % p + p * (l / p) = l := by rw [h₁, Nat.mod_add_div]
  rwa [Nat.mod_add_div, hright] at hsum
  -- END PROOF

end LeanLibrary.QuadraticContact
