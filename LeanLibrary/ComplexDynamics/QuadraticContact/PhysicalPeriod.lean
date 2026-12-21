module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem physical_period {g : ℂ → ℂ} {z : ℂ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : minimalPeriod (g^[p]) z = q)
    (hshort : ∀ j ≤ p * q, g^[j] z = z → p ∣ j) :
    minimalPeriod g z = p * q := by
  -- BEGIN PROOF
  have hperiod : IsPeriodicPt g (p * q) z := by
    change g^[p * q] z = z
    rw [iterate_mul, ← hr, iterate_minimalPeriod]
  have hpos := hperiod.minimalPeriod_pos (Nat.mul_pos hp hq)
  have hle := hperiod.minimalPeriod_le (Nat.mul_pos hp hq)
  obtain ⟨k, hk⟩ := hshort _ hle iterate_minimalPeriod
  have hreturn : IsPeriodicPt (g^[p]) k z := by
    change (g^[p])^[k] z = z
    rw [← iterate_mul, ← hk, iterate_minimalPeriod]
  have hdiv : q ∣ k := hr ▸ hreturn.minimalPeriod_dvd
  have hmul : p * q ∣ minimalPeriod g z := hk.symm ▸ Nat.mul_dvd_mul_left p hdiv
  exact le_antisymm hle (Nat.le_of_dvd hpos hmul)
  -- END PROOF

end LeanLibrary.QuadraticContact
