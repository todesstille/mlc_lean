module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Defs

public section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

theorem petal_threshold {A a : ℂ} {ν : ℕ} (hn : 0 < ν) (ha : A ≠ 0) {r : ℝ} (hr : 0 < r)
    (hb : ∀ z ∉ ball a r, (petalScale a A ν z).re ≤ ((ν:ℝ)*‖A‖*r^ν)⁻¹) :
    ∃ T : ℝ, 0 < T ∧ highPetal (petalScale a A ν) T ⊆ ball a r ∧
      a ∉ highPetal (petalScale a A ν) T := by
  -- BEGIN PROOF
  let R : ℝ := ((ν : ℝ) * ‖A‖ * r^ν)⁻¹
  have hn' : 0 < (ν : ℝ) := by exact_mod_cast hn
  have hR : 0 < R := inv_pos.mpr (mul_pos (mul_pos hn' (norm_pos_iff.mpr ha)) (pow_pos hr ν))
  have hT : 0 < R + 1 := by linarith
  refine ⟨R + 1, hT, ?_, ?_⟩
  · intro z hz
    by_contra hnz
    have hlt : R + 1 < (petalScale a A ν z).re := hz
    have hle : (petalScale a A ν z).re ≤ R := hb z hnz
    linarith
  · intro hz
    change R + 1 < (petalScale a A ν a).re at hz
    simp [petalScale, zero_pow hn.ne'] at hz
    exact (not_lt_of_ge hT.le) hz
  -- END PROOF

end LeanLibrary.ParabolicIsolation
