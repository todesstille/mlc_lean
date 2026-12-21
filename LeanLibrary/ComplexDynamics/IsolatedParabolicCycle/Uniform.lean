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

theorem trapped_union {P : Set ℂ} {c : ℂ} {m : ℕ} {r : ℝ}
    (hi : ∀ a ∈ P, trappedAt c a m r)
    (hs : ∀ a ∈ P, ∀ z ∈ ball a r,
      (∀ n : ℕ, ((quadraticMap c)^[m])^[n] z ∈ isolatingUnion P r) →
      ∀ n : ℕ, ((quadraticMap c)^[m])^[n] z ∈ ball a r)
    {x : ℂ} (hx : x ∈ juliaBoundary c)
    (ho : ∀ n : ℕ, ((quadraticMap c)^[m])^[n] x ∈ isolatingUnion P r) : x ∈ P := by
  -- BEGIN PROOF
  have hstart : x ∈ isolatingUnion P r := ho 0
  obtain ⟨a, haUnion⟩ := mem_iUnion.mp hstart
  obtain ⟨ha, hball⟩ := mem_iUnion.mp haUnion
  have he : x = a := hi a ha x hx (hs a ha x hball ho)
  exact he.symm ▸ ha
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle
