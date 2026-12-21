module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem left_analytic {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V)
    (ha : AnalyticOnNhd ℂ P.inv (band P.width)) (hs : band (P.width-1) ⊆ band P.width) :
    AnalyticOnNhd ℂ (fun w => f (P.inv w)) (band (P.width-1)) := by
  -- BEGIN PROOF
  intro w hw
  have hw' := hs hw
  exact (P.analytic _ (P.domain (P.covers hw'))).comp (ha w hw')
  -- END PROOF

end LeanLibrary.FatouStrip
