module

public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Defs

public section

namespace LeanLibrary.IsolatedParabolicCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation

theorem stay_in_phase {P : Set ℂ} {f : ℂ → ℂ} {a z : ℂ} {r δ : ℝ} (hz : z ∈ ball a r)
    (hm : MapsTo f (ball a r) (ball a (δ/2)))
    (hs : ∀ w ∈ isolatingUnion P r, w ∈ ball a (δ/2) → w ∈ ball a r)
    (hi : ∀ n : ℕ, f^[n] z ∈ isolatingUnion P r) : ∀ n : ℕ, f^[n] z ∈ ball a r := by
  -- BEGIN PROOF
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
      apply hs _ (hi (n + 1))
      rw [Function.iterate_succ_apply' f n z]
      exact hm ih
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle
