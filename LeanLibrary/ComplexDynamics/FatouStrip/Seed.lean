module

public import LeanLibrary.ComplexDynamics.FatouStrip.Defs

public section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

theorem seed_in_band {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V)
    {z : ℂ} (hz : z ∈ P.region) (hf : f z ∈ P.region)
    (hs : ∀ w : ℂ, w ∈ band (P.width-1) ↔ w ∈ band P.width ∧ w+1 ∈ band P.width) :
    P.coord z ∈ band (P.width-1) := by
  -- BEGIN PROOF
  refine (hs (P.coord z)).mpr ⟨P.maps hz, ?_⟩
  rw [← P.abel z hz hf]
  exact P.maps hf
  -- END PROOF

end LeanLibrary.FatouStrip
