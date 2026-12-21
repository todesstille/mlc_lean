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

theorem finite_gap {P : Set ℂ} (hp : P.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ P, ∀ y ∈ P, dist x y < r → x = y := by
  -- BEGIN PROOF
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ P, ∀ y ∈ P, dist x y < r → x = y := by
    refine (eventually_all_finite hp).mpr fun x _ => ?_
    refine (eventually_all_finite hp).mpr fun y _ => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ _ => h
    · have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < dist x y :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.mpr h))
      exact hsmall.mono fun _ hr hd => (lt_asymm hr hd).elim
  have hp' : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hp'.and he).exists
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle
