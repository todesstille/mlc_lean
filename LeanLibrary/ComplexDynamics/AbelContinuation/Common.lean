module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem common_time {h Φ : ℂ → ℂ} {P U : Set ℂ}
    (ha : IsAbelFatouCoordOn h Φ P) (hU : Absorbed h U P)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    ∃ n : ℕ, h^[n] z ∈ P ∧ h^[n] w ∈ P := by
  -- BEGIN PROOF
  obtain ⟨j, hj⟩ := hU.entry z hz
  obtain ⟨k, hk⟩ := hU.entry w hw
  refine ⟨j + k, ?_, ?_⟩
  · rw [Nat.add_comm j k, Function.iterate_add_apply]
    exact ha.mapsTo.iterate k hj
  · rw [Function.iterate_add_apply]
    exact ha.mapsTo.iterate j hk
  -- END PROOF

end LeanLibrary.AbelContinuation
