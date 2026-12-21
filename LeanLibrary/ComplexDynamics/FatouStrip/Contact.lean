module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem petal_contact {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) :
    ∃ z ∈ P.region, f z ∈ P.region := by
  -- BEGIN PROOF
  obtain ⟨c, hc, hcV, hfc⟩ := P.access
  have hf : f c ∈ P.region := hfc.symm ▸ P.value
  have hn : f ⁻¹' P.region ∈ 𝓝 c :=
    (P.analytic c hcV).continuousAt (P.openRegion.mem_nhds hf)
  obtain ⟨z, hz⟩ := mem_closure_iff_nhds.mp hc _ hn
  exact ⟨z, hz.2, hz.1⟩
  -- END PROOF

end LeanLibrary.FatouStrip
