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

theorem free_away {c : ℂ} {K J : Set ℂ} (hk : IsCompact K) (hj : IsCompact J)
    (hn : ∀ x ∈ K, x ∉ J) (hi : ∀ n : ℕ, (quadraticMap c)^[n] 0 ∈ K) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ J, freeDisk c x R := by
  -- BEGIN PROOF
  obtain ⟨R, hR, hsep⟩ := separated_compacts hk hj hn
  refine ⟨R, hR, fun x hx n => hsep _ ?_ x hx⟩
  have he : quadraticMap c 0 = c := by simp [quadraticMap_def]
  simpa only [iterate_succ_apply, he] using hi (n + 1)
  -- END PROOF

end LeanLibrary.ParabolicPostclosure
