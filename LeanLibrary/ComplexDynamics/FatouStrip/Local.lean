module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem local_translation {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V)
    {z : ℂ} (hz : z ∈ P.region) (hf : f z ∈ P.region)
    (ho : IsOpen (band P.width)) (ha : AnalyticOnNhd ℂ P.inv (band P.width)) :
    (fun w => f (P.inv w)) =ᶠ[𝓝 (P.coord z)] (fun w => P.inv (w+1)) := by
  -- BEGIN PROOF
  have hb := P.maps hz
  have he := P.left hz
  have hfc : ContinuousAt f (P.inv (P.coord z)) := by
    change P.inv (P.coord z) = z at he
    rw [he]
    exact (P.analytic z (P.domain hz)).continuousAt
  have hc := hfc.comp (ha _ hb).continuousAt
  have hmem : f (P.inv (P.coord z)) ∈ P.region := by
    change P.inv (P.coord z) = z at he
    rwa [he]
  filter_upwards [ho.mem_nhds hb, hc (P.openRegion.mem_nhds hmem)] with w hw hfw
  have hab := P.abel (P.inv w) (P.covers hw) hfw
  have hrw : P.coord (P.inv w) = w := P.right hw
  rw [hrw] at hab
  exact ((congrArg P.inv hab).symm.trans (P.left hfw)).symm
  -- END PROOF

end LeanLibrary.FatouStrip
