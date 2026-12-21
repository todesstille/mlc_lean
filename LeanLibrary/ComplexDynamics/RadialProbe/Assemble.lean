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

theorem probe_assemble {F : ℂ → ℂ} {u : ℂ} {ε δ t ρ : ℝ} (hu : ‖u‖ = 1)
    (ht : 0 < t) (hs : t < 1/4) (hd : 4*t < δ)
    (hp : 0 < ρ) (hr : ρ < 2*t)
    (hx : dist (F (radialIn u ρ)) (F (radialIn u t)) < ε/2)
    (ha : ∀ z ∈ capArc (capCenter u t) (t+ρ), ∀ w ∈ capArc (capCenter u t) (t+ρ),
      dist (F z) (F w) < ε/2) : CutNear F u (F (radialIn u t)) ε δ := by
  -- BEGIN PROOF
  have hρ : ρ < 1 := by linarith
  obtain ⟨haρ, hu'⟩ := cap_depth hu ht hp hρ
  refine ⟨capCenter u t, t+ρ, strict_cap hu ht hs hp hr, hu',
    (cap_near hu ht hr).trans (ball_subset_ball hd.le), ?_⟩
  intro z hz
  apply mem_ball.mpr
  have hc := ha z hz (radialIn u ρ) haρ
  have htri := dist_triangle (F z) (F (radialIn u ρ)) (F (radialIn u t))
  linarith
  -- END PROOF

end LeanLibrary.RadialProbe
