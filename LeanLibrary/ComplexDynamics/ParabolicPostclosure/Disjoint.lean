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

theorem phase_away {c a : ℂ} {m k : ℕ} {U : Set ℂ} (hu : cyclePoints c a m ⊆ U)
    (hi : ∀ n : ℕ, (quadraticMap c)^[n] 0 ∈ interior (filled c))
    (hs : ∀ z ∈ phaseCompact (quadraticMap c) a m k,
      z ∈ cyclePoints c a m ∨ ∃ n : ℕ, z = (quadraticMap c)^[n] 0) :
    ∀ x ∈ phaseCompact (quadraticMap c) a m k, x ∉ juliaBoundary c \ U := by
  -- BEGIN PROOF
  intro x hx hbad
  rcases hs x hx with hc | ⟨n, rfl⟩
  · exact hbad.2 (hu hc)
  · exact hbad.1.2 (hi n)
  -- END PROOF

end LeanLibrary.ParabolicPostclosure
