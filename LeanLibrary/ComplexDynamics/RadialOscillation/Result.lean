module

public import LeanLibrary.ComplexDynamics.RadialOscillation.Disk
public import LeanLibrary.ComplexDynamics.RadialOscillation.Distance
public import LeanLibrary.ComplexDynamics.RadialOscillation.Schwarz
public import LeanLibrary.ComplexDynamics.RadialOscillation.Ratio
public import LeanLibrary.ComplexDynamics.RadialOscillation.Combine

public section
noncomputable section

namespace LeanLibrary.RadialOscillation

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
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts

theorem small_radial_change {K : Set ℂ} {f : ℂ → ℂ} {ε : ℝ} (h : OuterMap K f)
    (he : 0 < ε) : ∃ L δ : ℝ, 1 < L ∧ L ≤ 2 ∧ 0 < δ ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t < δ → ∀ ρ ∈ Ioo t (L*t),
        ρ < 1 ∧ dist (outerPoint K f (radialIn u ρ)) (outerPoint K f (radialIn u t)) < ε := by
  obtain ⟨r,R,hr,ht,hR,hb⟩ := outer_band_small h
  obtain ⟨L,hl,hl',hs⟩ := small_scale_ratio he hR
  refine ⟨L,(1-r)/2,hl,hl',by linarith,?_⟩
  intro u hu t hp hd ρ hρ
  have hh := hρ.2.trans_le (mul_le_mul_of_nonneg_right hl' hp.le)
  have he' := radial_distance hu hρ.1
  refine ⟨by linarith,lt_of_le_of_lt ?_ (hs t ρ hp hρ.2)⟩
  exact oscillation_radius (outer_band_analytic h hr).1 hb
    (radial_disk hu hr hp (by linarith)) he' hp hh
    (fun _ _ ha hb' hw => local_oscillation ha hb' hp hw)

end LeanLibrary.RadialOscillation
