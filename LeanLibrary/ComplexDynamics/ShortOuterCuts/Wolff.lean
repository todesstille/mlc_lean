module

public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Defs

public section

namespace LeanLibrary.ShortOuterCuts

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

theorem wolff_scale {F : ℂ → ℂ} {ε L r : ℝ} (ha : DifferentiableOn ℂ F (outerBand r))
    (hi : InjOn F (outerBand r)) (hl : 1 < L)
    (hb : ENNReal.ofReal (2*Real.pi) * volume (F '' outerBand r) <
      (ENNReal.ofReal ε)^2 * ENNReal.ofReal (Real.log L))
    (u : ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ ρ ∈ Ioo t (L*t), (circleImageLength F (outerBand r) u ρ)^2 < (ENNReal.ofReal ε)^2 := by
  -- BEGIN PROOF
  have ho : IsOpen (outerBand r) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hc : L * t / t = L := mul_div_cancel_right₀ L ht.ne'
  apply TauCeti.exists_circleImageLength_sq_lt_of_volume_image
    (fun z hz => (ha z hz).differentiableAt (ho.mem_nhds hz))
    ho.measurableSet.nullMeasurableSet hi u ht
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hl ht)
  simpa only [hc] using hb
  -- END PROOF

end LeanLibrary.ShortOuterCuts
