module

public import LeanLibrary.ComplexDynamics.ParabolicPostclosure.Defs

public section

namespace LeanLibrary.ParabolicPostclosure

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk

theorem phase_covers {f : ℂ → ℂ} (a : ℂ) {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    f^[n] 0 ∈ phaseCompact f a m k := by
  -- BEGIN PROOF
  by_cases hk : n < k
  · exact Or.inl ⟨n, hk, rfl⟩
  · right
    have he : n - k + k = n := Nat.sub_add_cancel (le_of_not_gt hk)
    have hcover := finite_cycle_covers (f := f) (z := f^[k] 0) hm
      (K := insert a (Set.range (fun j : ℕ => f^[m * j + k] 0))) (fun j => by
        rw [← Function.iterate_mul, ← Function.iterate_add_apply]
        exact mem_insert_of_mem _ (mem_range_self j)) (n - k)
    rwa [← Function.iterate_add_apply, he] at hcover
  -- END PROOF

end LeanLibrary.ParabolicPostclosure
