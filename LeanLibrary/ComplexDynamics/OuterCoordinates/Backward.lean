module

public import LeanLibrary.ComplexDynamics.OuterCoordinates.Defs

public section

namespace LeanLibrary.OuterCoordinates

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap

theorem point_inside {K : Set ℂ} {f : ℂ → ℂ} (h : OuterMap K f)
    {w : ℂ} (hw : w ∈ Kᶜ) :
    outerCoord f w ∈ puncturedBall ∧ outerPoint K f (outerCoord f w) = w := by
  -- BEGIN PROOF
  have hn : w ≠ 0 := fun he => hw (he.symm ▸ h.continuum.zero)
  have hi : w⁻¹ ∈ invDomain K := Or.inr (by rw [inv_inv]; exact hw)
  have hb : outerCoord f w ∈ unitBall := h.normalized.bijOn.mapsTo hi
  have hf : outerCoord f w ≠ 0 := by
    intro he
    have hz : f w⁻¹ = f 0 := he.trans h.normalized.map_base.symm
    exact (inv_ne_zero hn) (h.normalized.bijOn.injOn hi h.normalized.base_mem hz)
  have hp := h.normalized.bijOn.injOn.leftInvOn_invFunOn hi
  exact ⟨⟨hb, fun hh => hf (mem_singleton_iff.mp hh)⟩,
    by simp only [outerPoint, outerCoord, innerParam, hp, inv_inv]⟩
  -- END PROOF

end LeanLibrary.OuterCoordinates
