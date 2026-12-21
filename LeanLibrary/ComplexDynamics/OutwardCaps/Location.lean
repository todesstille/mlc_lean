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

theorem cap_near {u : ℂ} {t ρ : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t) (hr : ρ < 2*t) :
    closedBall (capCenter u t) (t+ρ) ⊆ ball u (4*t) := by
  -- BEGIN PROOF
  have hd : dist (capCenter u t) u = t := by
    have he : capCenter u t - u = (t : ℂ) * u := by
      simp only [capCenter, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [dist_eq_norm, he, norm_mul, hu, mul_one, Complex.norm_of_nonneg ht.le]
  intro z hz
  have hz' := mem_closedBall.mp hz
  apply mem_ball.mpr
  calc
    dist z u ≤ dist z (capCenter u t) + dist (capCenter u t) u := dist_triangle _ _ _
    _ < 4 * t := by rw [hd]; linarith
  -- END PROOF

end LeanLibrary.OutwardCaps
