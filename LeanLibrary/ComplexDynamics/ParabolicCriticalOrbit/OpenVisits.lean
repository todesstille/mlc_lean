module

public import LeanLibrary.ComplexDynamics.ParabolicCriticalOrbit.Defs

public section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

theorem visits_open {f : ℂ → ℂ} {S : Set ℂ} (hf : Continuous f) (ho : IsOpen S) : IsOpen (visits f S) := by
  -- BEGIN PROOF
  have he : visits f S = ⋃ n : ℕ, (f^[n]) ⁻¹' S := by
    ext z
    rw [mem_iUnion]
    rfl
  rw [he]
  exact isOpen_iUnion fun n => ho.preimage (hf.iterate n)
  -- END PROOF

end LeanLibrary.ParabolicCriticalOrbit
