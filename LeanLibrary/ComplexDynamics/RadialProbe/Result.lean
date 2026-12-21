module

public import LeanLibrary.ComplexDynamics.RadialProbe.Scale
public import LeanLibrary.ComplexDynamics.RadialProbe.Center
public import LeanLibrary.ComplexDynamics.RadialProbe.Threshold
public import LeanLibrary.ComplexDynamics.RadialProbe.AtDepth
public import LeanLibrary.ComplexDynamics.RadialProbe.Assemble

public section
noncomputable section

namespace LeanLibrary.RadialProbe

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
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps

theorem radial_probe {K : Set ℂ} {f : ℂ → ℂ} {u : ℂ} {ε δ : ℝ}
    (h : OuterMap K f) (hu : ‖u‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, CutNear (outerPoint K f) u (outerPoint K f (radialIn u t)) ε δ := by
  have he' := half_pos he
  obtain ⟨L,D,hl,hL,hD,hm⟩ := small_radial_change h he'
  obtain ⟨hg,hg'⟩ := shifted_ratio hl
  obtain ⟨η,hη,hb⟩ := wolff_budget he' hg
  obtain ⟨r,hr,ht,hv⟩ := small_band_area h hη
  obtain ⟨ha,hi⟩ := outer_band_analytic h hr
  filter_upwards [probe_threshold ht hd hD] with t hs
  obtain ⟨hp,hq,hw,hh,hk⟩ := hs
  obtain ⟨b,hb',hs'⟩ := wolff_scale ha hi hg (hb _ hv) (capCenter u t) (by positivity : 0 < 2*t)
  have hj := hg' t b hb'
  have hn := hp.trans hj.1
  have hl' := hj.2.trans_le (mul_le_mul_of_nonneg_right hL hp.le)
  rw [← show t+(b-t) = b by ring] at hs'
  exact probe_assemble hu hp hq hh hn hl' (hm u hu t hp hw _ hj).2
    (shifted_short ha (center_norm hu hp) hp hn hl' hk he' hs')

end LeanLibrary.RadialProbe
