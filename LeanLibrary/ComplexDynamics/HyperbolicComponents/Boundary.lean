module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem boundary_outside {p : ℕ} {b c : ℂ} (ho : IsOpen (locus p))
    (hc : c ∈ frontier (region p b)) :
    c ∈ closure (locus p) ∧ c ∉ locus p := by
  -- BEGIN PROOF
  refine ⟨closure_mono (connectedComponentIn_subset (locus p) b) hc.1, ?_⟩
  intro hcp
  have hn : connectedComponentIn (locus p) c ∈ 𝓝 c :=
    connectedComponentIn_mem_nhds (ho.mem_nhds hcp)
  obtain ⟨a, hac, hab⟩ := mem_closure_iff_nhds.mp hc.1 _ hn
  have heq : connectedComponentIn (locus p) c = region p b :=
    (connectedComponentIn_eq hac).trans (connectedComponentIn_eq hab).symm
  exact hc.2 (mem_interior_iff_mem_nhds.mpr (heq ▸ hn))
  -- END PROOF

end LeanLibrary.HyperbolicComponents
