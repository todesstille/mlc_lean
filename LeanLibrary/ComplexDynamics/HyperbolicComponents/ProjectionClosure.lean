module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem parameter_limit {p : ℕ} {K : Set ℂ} {w : ℂ × ℂ} (hp : 0 < p)
    (hK : K ⊆ disk) (hw : w ∈ closure (marked p K)) :
    w.1 ∈ closure (locus p) := by
  -- BEGIN PROOF
  have hsub : marked p K ⊆ Prod.fst ⁻¹' closure (locus p) := by
    intro v hv
    change minimalPeriod (quadraticMap v.1) v.2 = p ∧ value p v ∈ K at hv
    have hatt : ‖value p v‖ < 1 := by
      simpa only [disk, mem_ball, dist_zero_right] using hK hv.2
    exact subset_closure (show v.1 ∈ locus p from ⟨v.2, hp, hv.1, hatt⟩)
  exact closure_minimal hsub (isClosed_closure.preimage continuous_fst) hw
  -- END PROOF

end LeanLibrary.HyperbolicComponents
