module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem local_abel_formula {h Φ Ψ : ℂ → ℂ} {P : Set ℂ} {n : ℕ} {z : ℂ}
    (hc : Compatible h Φ Ψ P) (ho : IsOpen P) (hn : h^[n] z ∈ P)
    (ht : ContinuousAt (h^[n]) z) :
    Ψ =ᶠ[𝓝 z] (fun w => Φ (h^[n] w) - n) := by
  -- BEGIN PROOF
  exact (ht.eventually_mem (ho.mem_nhds hn)).mono (fun w hw ↦ hc w n hw)
  -- END PROOF

end LeanLibrary.AbelContinuation
