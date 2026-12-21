module

public import LeanLibrary.ComplexDynamics.OuterBands.Defs

public section

namespace LeanLibrary.OuterBands

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates

theorem outer_avoid_disk {K : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (h : OuterMap K f)
    (hr : r < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
      ∀ w ∈ U, w ∉ K → r < ‖outerCoord f w‖ := by
  -- BEGIN PROOF
  let E := closedBall (0 : ℂ) r
  let A := innerParam K f '' E
  have he : E ⊆ unitBall := by
    intro z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr)
  have hc := inner_conformal h
  have ha : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hc.analytic.continuousOn.mono he)
  have hi : A ⊆ invDomain K := by
    rintro z ⟨v, hv, rfl⟩
    exact hc.bijective.mapsTo (he hv)
  refine ⟨(invertRegion A)ᶜ, ?_, ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      exact inversion_avoids ha.isBounded
    · have hnot : w⁻¹ ∉ A := fun hin => hw ⟨hw0, hin⟩
      have hn : Aᶜ ∈ 𝓝 w⁻¹ := ha.isClosed.isOpen_compl.mem_nhds hnot
      exact ((continuousAt_inv₀ hw0).tendsto.eventually hn).mono
        (fun _ hz hreg => hz hreg.2)
  · intro w hw hreg
    have hh := hi hreg.2
    exact (hh.resolve_left (inv_ne_zero hreg.1)) (by rwa [inv_inv])
  · intro w hw hwK
    by_contra hn
    have hz : outerCoord f w ∈ E := mem_closedBall_zero_iff.mpr (le_of_not_gt hn)
    have hw0 : w ≠ 0 := fun hzero => hwK (hzero.symm ▸ h.continuum.zero)
    have hp : (innerParam K f (outerCoord f w))⁻¹ = w := (point_inside h hwK).2
    have hback : innerParam K f (outerCoord f w) = w⁻¹ := by
      simpa only [inv_inv] using congrArg (fun z : ℂ => z⁻¹) hp
    exact hw ⟨hw0, outerCoord f w, hz, hback⟩
  -- END PROOF

end LeanLibrary.OuterBands
