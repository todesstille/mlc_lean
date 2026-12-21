module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem common_injective {h Φ Ψ : ℂ → ℂ} {P U : Set ℂ}
    (ha : IsAbelFatouCoordOn h Φ P) (hU : Absorbed h U P) (hc : Compatible h Φ Ψ P)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) {n : ℕ} (hn : h^[n] z ∈ P)
    (hm : h^[n] w ∈ P) (he : Ψ z = Ψ w) : z = w := by
  -- BEGIN PROOF
  rw [hc z n hn, hc w n hm, sub_eq_add_neg, sub_eq_add_neg] at he
  exact hU.injective.iterate hU.invariant n hz hw
    (ha.injOn hn hm (add_right_cancel he))
  -- END PROOF

end LeanLibrary.AbelContinuation
