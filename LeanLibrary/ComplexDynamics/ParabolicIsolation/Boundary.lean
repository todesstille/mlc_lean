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

theorem boundary_forbids {c : ℂ} {m : ℕ} {x : ℂ} (hx : x ∈ juliaBoundary c)
    {S : Set ℂ} (hi : S ⊆ interior (filled c)) :
    ¬ ∃ n : ℕ, ((quadraticMap c)^[m])^[n] x ∈ S := by
  -- BEGIN PROOF
  rintro ⟨n, hn⟩
  have hb := boundary_iterate (boundary_julia c) (m * n) hx
  rw [Function.iterate_mul] at hb
  exact hb.2 (hi hn)
  -- END PROOF

end LeanLibrary.ParabolicIsolation
