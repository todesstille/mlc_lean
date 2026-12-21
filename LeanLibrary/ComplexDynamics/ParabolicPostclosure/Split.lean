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

theorem phase_split {c a z : ℂ} {m k : ℕ} (hz : z ∈ phaseCompact (quadraticMap c) a m k) :
    z ∈ cyclePoints c a m ∨ ∃ n : ℕ, z = (quadraticMap c)^[n] 0 := by
  -- BEGIN PROOF
  unfold phaseCompact at hz
  rcases hz with hz | hz
  · obtain ⟨i, _, rfl⟩ := hz
    exact Or.inr ⟨i, rfl⟩
  · unfold cycleCompact at hz
    obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.mp hz
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact Or.inl ⟨i, Finset.mem_range.mp hi, rfl⟩
    · obtain ⟨n, rfl⟩ := hw
      exact Or.inr ⟨i + (m * n + k), (iterate_add_apply (quadraticMap c) i (m * n + k) 0).symm⟩
  -- END PROOF

end LeanLibrary.ParabolicPostclosure
