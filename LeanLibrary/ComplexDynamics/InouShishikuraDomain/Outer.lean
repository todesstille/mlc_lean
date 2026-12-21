module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem transfer_model {h φ : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ φ z) (hn : deriv φ z ≠ 0)
    (hm : AnalyticAt ℂ model z) (he : h ∘ φ =ᶠ[𝓝 z] model) :
    AnalyticAt ℂ h (φ z) ∧ deriv h (φ z) * deriv φ z = deriv model z := by
  -- BEGIN PROOF
  have hh := (analyticAt_comp_iff_of_deriv_ne_zero ha hn).mp (hm.congr he.symm)
  exact ⟨hh, (deriv_comp z hh.differentiableAt ha.differentiableAt).symm.trans he.deriv_eq⟩
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
