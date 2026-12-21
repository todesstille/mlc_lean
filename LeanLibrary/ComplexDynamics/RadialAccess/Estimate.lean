module

public import LeanLibrary.ComplexDynamics.RadialAccess.Defs

public section

namespace LeanLibrary.RadialAccess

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

theorem approach_estimate {E : ℂ → ℂ} {y w : ℂ} {A B : Set ℂ} {ε : ℝ}
    (hi : (A ∩ B).Nonempty)
    (ha : MapsTo E A (ball y (ε/2))) (hb : MapsTo E B (ball w (ε/2))) :
    dist w y < ε := by
  -- BEGIN PROOF
  obtain ⟨z, hza, hzb⟩ := hi
  have hy := mem_ball.mp (ha hza)
  have hw := mem_ball.mp (hb hzb)
  calc
    dist w y ≤ dist w (E z) + dist (E z) y := dist_triangle _ _ _
    _ < ε := by rw [dist_comm w (E z)]; linarith
  -- END PROOF

end LeanLibrary.RadialAccess
