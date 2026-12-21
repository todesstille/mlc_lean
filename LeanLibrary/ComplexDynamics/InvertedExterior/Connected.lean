module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem external_connected {K : Set ℂ} (h : FullContinuum K)
    (ho : IsOpen (invDomain K)) : IsConnected (invDomain K) := by
  -- BEGIN PROOF
  let A : Set ℂ := Inv.inv '' Kᶜ
  have hc : ContinuousOn (Inv.inv : ℂ → ℂ) Kᶜ :=
    fun z hz => (continuousAt_inv₀ (fun he : z = 0 => hz (he.symm ▸ h.zero))).continuousWithinAt
  have he : A = invertRegion Kᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨inv_ne_zero (fun he : w = 0 => hw (he.symm ▸ h.zero)), by simpa only [inv_inv] using hw⟩
    · intro hz
      exact ⟨z⁻¹, hz.2, inv_inv z⟩
  have hA : IsConnected A := h.outside.image _ hc
  rw [he] at hA
  have hzero : (0 : ℂ) ∈ closure (invertRegion Kᶜ) := by
    have hu : invDomain K ∈ 𝓝 (0 : ℂ) := ho.mem_nhds (Or.inl rfl)
    have hpunctured : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ :=
      self_mem_nhdsWithin
    have hne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 :=
      hpunctured.mono fun _ hz => mt mem_singleton_iff.mpr hz
    have ht : Tendsto (id : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hne, nhdsWithin_le_nhds hu] with z hn hz
    have hu' : z = 0 ∨ z⁻¹ ∉ K := hz
    exact ⟨hn, hu'.resolve_left hn⟩
  refine hA.subset_closure (fun _ hz => Or.inr hz.2) ?_
  intro z hz
  rcases hz with h0 | hz
  · simpa only [h0] using hzero
  · by_cases h0 : z = 0
    · exact h0.symm ▸ hzero
    · exact subset_closure ⟨h0, hz⟩
  -- END PROOF

end LeanLibrary.InvertedExterior
