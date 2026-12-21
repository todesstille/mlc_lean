module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem compatible_on {h Φ Ψ : ℂ → ℂ} {P : Set ℂ} (hc : Compatible h Φ Ψ P) :
    EqOn Ψ Φ P := by
  -- BEGIN PROOF
  intro z hz
  simpa using hc z 0 (by simpa using hz)
  -- END PROOF

end LeanLibrary.AbelContinuation
