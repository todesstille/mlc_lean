module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem visits_inside {c a : ℂ} {m : ℕ} {S : Set ℂ} (hm : 0 < m)
    (hl : ∀ z ∈ S, Tendsto (fun n : ℕ => (quadraticMap c)^[m*n] z) atTop (𝓝 a)) :
    visits (quadraticMap c) S ⊆ filled c := by
  -- BEGIN PROOF
  rintro z ⟨k, hk⟩
  by_contra hz
  have hindex : Tendsto (fun n : ℕ => m * n + k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ m * n := Nat.mul_le_mul_right n hm
      _ ≤ m * n + k := Nat.le_add_right _ _
  have hescape : Tendsto (fun n : ℕ => ‖(quadraticMap c)^[m*n+k] z‖) atTop atTop :=
    (outside_criterion.mp (outside_iff.mpr hz)).comp hindex
  apply (hl _ hk).norm.not_tendsto (disjoint_nhds_atTop _)
  simpa only [Function.iterate_add_apply] using hescape
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
