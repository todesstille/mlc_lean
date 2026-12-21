module

public import LeanLibrary.ComplexDynamics.RadialOscillation.Defs

public section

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

theorem oscillation_radius {F : ℂ → ℂ} {u : ℂ} {t ρ R r : ℝ}
    (hf : DifferentiableOn ℂ F (outerBand r))
    (hb : MapsTo F (outerBand r) (ball (0 : ℂ) R))
    (hd : ball (radialIn u t) t ⊆ outerBand r)
    (he : dist (radialIn u ρ) (radialIn u t) = ρ-t) (ht : 0 < t) (hs : ρ < 2*t)
    (hm : ∀ z w : ℂ, DifferentiableOn ℂ F (ball z t) →
      MapsTo F (ball z t) (ball (0 : ℂ) R) → w ∈ ball z t →
      dist (F w) (F z) ≤ (2*R)/t * dist w z) :
    dist (F (radialIn u ρ)) (F (radialIn u t)) ≤ (2*R)/t * (ρ-t) := by
  -- BEGIN PROOF
  have hw : radialIn u ρ ∈ ball (radialIn u t) t := by
    apply mem_ball.mpr
    rw [he]
    linarith
  calc
    dist (F (radialIn u ρ)) (F (radialIn u t)) ≤ (2*R)/t * dist (radialIn u ρ) (radialIn u t) :=
      hm _ _ (hf.mono hd) (hb.mono_left hd) hw
    _ = _ := by rw [he]
  -- END PROOF

end LeanLibrary.RadialOscillation
