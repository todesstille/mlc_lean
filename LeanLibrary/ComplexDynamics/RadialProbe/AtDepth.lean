module

public import LeanLibrary.ComplexDynamics.RadialProbe.Defs

public section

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

theorem shifted_short {F : ℂ → ℂ} {u : ℂ} {ε r t ρ : ℝ} (ha : DifferentiableOn ℂ F (outerBand r))
    (hu : 1 ≤ ‖capCenter u t‖) (ht : 0 < t) (hp : 0 < ρ) (hr : ρ < 2*t)
    (hs : 3*t < 1-r) (he : 0 < ε)
    (hb : (circleImageLength F (outerBand r) (capCenter u t) (t+ρ))^2 < (ENNReal.ofReal ε)^2) :
    ∀ z ∈ capArc (capCenter u t) (t+ρ), ∀ w ∈ capArc (capCenter u t) (t+ρ),
      dist (F z) (F w) < ε := by
  -- BEGIN PROOF
  have hpos : 0 < t+ρ := add_pos ht hp
  have hlt : t+ρ < 1-r := by linarith
  intro z hz w hw
  exact short_of_square he (cap_chord ha hpos (shifted_band hu hlt) hz hw) hb
  -- END PROOF

end LeanLibrary.RadialProbe
