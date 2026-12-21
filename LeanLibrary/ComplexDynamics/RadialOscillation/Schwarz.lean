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

theorem local_oscillation {F : ℂ → ℂ} {z w : ℂ} {R t : ℝ}
    (ha : DifferentiableOn ℂ F (ball z t))
    (hb : MapsTo F (ball z t) (ball (0 : ℂ) R)) (ht : 0 < t) (hw : w ∈ ball z t) :
    dist (F w) (F z) ≤ (2*R)/t * dist w z := by
  -- BEGIN PROOF
  have hz : dist (F z) 0 < R := mem_ball.mp (hb (mem_ball_self ht))
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ha ?_ hw
  intro a haz
  apply mem_closedBall.mpr
  have ha0 : dist (F a) 0 < R := mem_ball.mp (hb haz)
  calc
    dist (F a) (F z) ≤ dist (F a) 0 + dist 0 (F z) := dist_triangle _ _ _
    _ ≤ 2*R := by
      rw [dist_comm (0 : ℂ) (F z)]
      linarith
  -- END PROOF

end LeanLibrary.RadialOscillation
