module

public import LeanLibrary.ComplexDynamics.SafeCaps.Defs

public section

namespace LeanLibrary.SafeCaps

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
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorApproaches
open LeanLibrary.DenseLanding

theorem choose_cap {E : ℂ → ℂ} {u x y : ℂ} {W : Set ℂ} {ε r s : ℝ}
    (hu : ‖u‖ = 1) (hs : MapsTo E (outerBand s) (W ∪ ball x (ε/2)))
    (hy : ε ≤ dist y x) (hc : CutNear E u y (ε/2) (1-max r s)) :
    ∃ p ∈ capFamily E W r, u ∈ ball p.1 p.2 := by
  -- BEGIN PROOF
  obtain ⟨v, b, hb, hv, hl, hm⟩ := hc
  have hn : ∀ z ∈ closedBall v b, max r s < ‖z‖ := by
    intro z hz
    have hdist := mem_ball.mp (hl hz)
    have htri := dist_triangle_right u 0 z
    rw [dist_zero_right, hu, dist_comm u z, dist_comm 0 z, dist_zero_right] at htri
    linarith
  refine ⟨(v, b), ⟨hb, fun z hz => show r < ‖z‖ from (le_max_left r s).trans_lt (hn z hz), ?_⟩, hv⟩
  intro z hz
  have hzs : z ∈ outerBand s :=
    ⟨(le_max_right r s).trans_lt (hn z (sphere_subset_closedBall hz.2)), mem_ball_zero_iff.mp hz.1⟩
  rcases hs hzs with hW | hx
  · exact hW
  · have hzy := mem_ball.mp (hm hz)
    have hzx := mem_ball.mp hx
    have htri := dist_triangle y (E z) x
    rw [dist_comm y (E z)] at htri
    linarith
  -- END PROOF

end LeanLibrary.SafeCaps
