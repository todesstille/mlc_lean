module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem normal_regular {φ : ℂ → ℂ} (h : IsNormalizer φ) (ho : IsOpen domainV) {z : ℂ} (hz : z ∈ domainV) :
    AnalyticAt ℂ φ z ∧ deriv φ z ≠ 0 := by
  -- BEGIN PROOF
  have hn := ho.mem_nhds hz
  have ha := h.differentiableOn.analyticAt hn
  exact ⟨ha, (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp ⟨domainV, hn, h.injOn⟩⟩
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
