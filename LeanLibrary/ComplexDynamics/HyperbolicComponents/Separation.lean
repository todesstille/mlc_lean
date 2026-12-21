module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem period_separation {p q : ℕ} {c : ℂ} (hc : c ∈ closure (locus p)) (hd : c ∈ locus q)
    (ho : IsOpen (locus q))
    (hu : ∀ a z w : ℂ, Attracts p a z → Attracts q a w → p = q) :
    p = q := by
  -- BEGIN PROOF
  obtain ⟨a, haq, hap⟩ := mem_closure_iff_nhds.mp hc (locus q) (ho.mem_nhds hd)
  obtain ⟨z, hz⟩ := hap
  obtain ⟨w, hw⟩ := haq
  exact hu a z w hz hw
  -- END PROOF

end LeanLibrary.HyperbolicComponents
