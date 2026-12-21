module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem right_analytic {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V)
    (ha : AnalyticOnNhd ℂ P.inv (band P.width))
    (hs : ∀ w ∈ band (P.width-1), w+1 ∈ band P.width) :
    AnalyticOnNhd ℂ (fun w => P.inv (w+1)) (band (P.width-1)) := by
  -- BEGIN PROOF
  intro w hw
  have ht : AnalyticAt ℂ (fun z : ℂ => z + 1) w := analyticAt_id.add analyticAt_const
  exact (ha _ (hs w hw)).comp (f := fun z : ℂ => z + 1) (x := w) ht
  -- END PROOF

end LeanLibrary.FatouStrip
