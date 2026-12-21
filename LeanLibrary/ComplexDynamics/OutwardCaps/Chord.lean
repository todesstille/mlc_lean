module

public import LeanLibrary.ComplexDynamics.OutwardCaps.Defs

public section

namespace LeanLibrary.OutwardCaps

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

theorem cap_chord {F : ℂ → ℂ} {v z w : ℂ} {r b : ℝ} (hf : DifferentiableOn ℂ F (outerBand r))
    (ht : 0 < b) (hi : capArc v b ⊆ outerBand r)
    (hz : z ∈ capArc v b) (hw : w ∈ capArc v b) :
    ENNReal.ofReal (dist (F z) (F w)) ≤ circleImageLength F (outerBand r) v b := by
  -- BEGIN PROOF
  obtain ⟨a, s, has, hm, he⟩ := ordered_arc ht hz hw
  have hc := arc_chord (open_band r) hf ht has hm hi
  rcases he with hzw | hwz
  · simpa only [hzw.1, hzw.2] using hc
  · rw [dist_comm]
    simpa only [hwz.1, hwz.2] using hc
  -- END PROOF

end LeanLibrary.OutwardCaps
