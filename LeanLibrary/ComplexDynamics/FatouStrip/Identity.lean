module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem continue_abel {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V)
    (hc : IsPreconnected (band (P.width-1)))
    (hl : AnalyticOnNhd ℂ (fun w => f (P.inv w)) (band (P.width-1)))
    (hr : AnalyticOnNhd ℂ (fun w => P.inv (w+1)) (band (P.width-1)))
    {w : ℂ} (hw : w ∈ band (P.width-1))
    (he : (fun t => f (P.inv t)) =ᶠ[𝓝 w] (fun t => P.inv (t+1))) :
    Translates P := by
  -- BEGIN PROOF
  exact fun _ ht => hl.eqOn_of_preconnected_of_eventuallyEq hr hc hw he ht
  -- END PROOF

end LeanLibrary.FatouStrip
