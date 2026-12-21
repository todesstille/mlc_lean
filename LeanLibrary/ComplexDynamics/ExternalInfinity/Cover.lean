module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem cover_by_inverse {g : ℂ → ℂ} (he : ∀ z, (externalPoint g z)⁻¹ = inverseValue g z)
    (hl : ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, R < ‖w‖ →
      w ≠ 0 ∧ w⁻¹ ∈ inverseValue g '' unitBall) : coversLarge g := by
  -- BEGIN PROOF
  filter_upwards [hl] with R hR
  intro w hw
  obtain ⟨hn, z, hz, heq⟩ := hR w hw
  have hz' : z ≠ 0 := by
    rintro rfl
    simp only [inverseValue, zero_div] at heq
    exact inv_ne_zero hn heq.symm
  have hh : (externalPoint g z)⁻¹ = w⁻¹ := (he z).trans heq
  exact ⟨z, ⟨hz, by simpa only [mem_singleton_iff] using hz'⟩, inv_injective hh⟩
  -- END PROOF

end LeanLibrary.ExternalInfinity
