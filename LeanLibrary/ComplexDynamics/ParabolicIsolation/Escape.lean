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

theorem enter_high {W f : ℂ → ℂ} {z a : ℂ} {r : ℝ}
    (hd : ∀ w ∈ ball a r, w ≠ a → f w ≠ a ∧ (W w).re + 1/2 ≤ (W (f w)).re)
    (hz : z ≠ a) (ht : ∀ n : ℕ, f^[n] z ∈ ball a r) (T : ℝ) :
    ∃ n : ℕ, f^[n] z ∈ highPetal W T := by
  -- BEGIN PROOF
  have hb (n : ℕ) : f^[n] z ≠ a ∧ (W z).re + (n : ℝ) / 2 ≤ (W (f^[n] z)).re := by
    induction n with
    | zero => simpa only [iterate_zero_apply, Nat.cast_zero, zero_div, add_zero, le_refl, and_true]
        using hz
    | succ n ih =>
      have hstep := hd _ (ht n) ih.1
      rw [iterate_succ_apply', Nat.cast_succ]
      exact ⟨hstep.1, by linarith [ih.2, hstep.2]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (T - (W z).re))
  refine ⟨n, ?_⟩
  change T < (W (f^[n] z)).re
  linarith [(hb n).2]
  -- END PROOF

end LeanLibrary.ParabolicIsolation
