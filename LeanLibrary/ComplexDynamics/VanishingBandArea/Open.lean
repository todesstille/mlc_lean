module

public import LeanLibrary.ComplexDynamics.VanishingBandArea.Defs

public section

namespace LeanLibrary.VanishingBandArea

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal

theorem band_image_open {K : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (h : OuterMap K f)
    (hr : 0 < r) : IsOpen (outerPoint K f '' outerBand r) := by
  -- BEGIN PROOF
  have he : outerPoint K f '' outerBand r = {w : ℂ | w ∉ K ∧ r < ‖outerCoord f w‖} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hb : z ∈ puncturedBall := ⟨mem_ball_zero_iff.mpr hz.2, by
        intro h0
        have hnorm : r < ‖z‖ := hz.1
        rw [mem_singleton_iff.mp h0, norm_zero] at hnorm
        exact hr.not_gt hnorm⟩
      obtain ⟨hK, hcoord⟩ := point_spec h hb
      exact ⟨hK, by rw [hcoord]; exact hz.1⟩
    · rintro ⟨hK, hn⟩
      obtain ⟨hb, hp⟩ := point_inside h hK
      exact ⟨outerCoord f w, ⟨hn, mem_ball_zero_iff.mp hb.1⟩, hp⟩
  rw [he]
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hwK : w ∈ Kᶜ := hw.1
  have hf : ContinuousAt (fun z => ‖outerCoord f z‖) w :=
    ((coordinate_analytic h w hwK).continuousAt).norm
  have hn := continuousAt_const.eventually_lt hf (show r < ‖outerCoord f w‖ from hw.2)
  have hk : ∀ᶠ z in 𝓝 w, z ∉ K := h.continuum.compact.isClosed.isOpen_compl.mem_nhds hwK
  exact hk.and hn
  -- END PROOF

end LeanLibrary.VanishingBandArea
