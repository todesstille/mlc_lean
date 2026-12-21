module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem inversion_avoids {B : Set ℂ} (hb : Bornology.IsBounded B) :
    ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∉ invertRegion B := by
  -- BEGIN PROOF
  have hb' : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ∉ B := hb
  have ht : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually hb')] with z hz
  intro hzB
  exact hz (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hzB.1) hzB.2
  -- END PROOF

end LeanLibrary.InvertedExterior
