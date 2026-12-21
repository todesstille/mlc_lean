module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem marked_limit {p : ℕ} {K : Set ℂ} {w : ℂ × ℂ} (hK : IsClosed K)
    (hf : Continuous (fun v : ℂ × ℂ => (quadraticMap v.1)^[p] v.2))
    (hv : Continuous (value p)) (hw : w ∈ closure (marked p K)) :
    (quadraticMap w.1)^[p] w.2 = w.2 ∧ value p w ∈ K := by
  -- BEGIN PROOF
  have hfixed : marked p K ⊆ {v : ℂ × ℂ | (quadraticMap v.1)^[p] v.2 = v.2} := by
    intro v hvMark
    change (quadraticMap v.1)^[p] v.2 = v.2
    rw [← hvMark.1]
    exact iterate_minimalPeriod
  have hvalue : marked p K ⊆ value p ⁻¹' K := fun _ h => h.2
  exact ⟨closure_minimal hfixed (isClosed_eq hf continuous_snd) hw,
    closure_minimal hvalue (hK.preimage hv) hw⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
