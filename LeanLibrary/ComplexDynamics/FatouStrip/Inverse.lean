module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem inverse_holomorphic {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V)
    (hd : ∀ z ∈ P.region, deriv P.coord z ≠ 0) :
    AnalyticOnNhd ℂ P.inv (band P.width) := by
  -- BEGIN PROOF
  intro w hw
  have hz : P.inv w ∈ P.region := P.covers hw
  have he : P.inv ∘ P.coord =ᶠ[𝓝 (P.inv w)] id :=
    (P.openRegion.eventually_mem hz).mono (fun z hz' ↦ P.left hz')
  have ha : AnalyticAt ℂ P.inv (P.coord (P.inv w)) :=
    (analyticAt_comp_iff_of_deriv_ne_zero (P.holomorphic _ hz) (hd _ hz)).mp
      (analyticAt_id.congr he.symm)
  exact P.right hw ▸ ha
  -- END PROOF

end LeanLibrary.FatouStrip
