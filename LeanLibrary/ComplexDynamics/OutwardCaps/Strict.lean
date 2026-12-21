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

theorem strict_cap {u : ℂ} {t ρ : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t) (hs : t < 1/4)
    (hp : 0 < ρ) (hr : ρ < 2*t) : OuterCap (capCenter u t) (t+ρ) := by
  -- BEGIN PROOF
  have hb : 0 < t + ρ := add_pos ht hp
  have hc : ‖capCenter u t‖ = 1 + t := by
    rw [capCenter, norm_mul, hu, mul_one, Complex.norm_of_nonneg (by positivity)]
  have he : (t + ρ)^2 < (3*t)^2 := (sq_lt_sq₀ hb.le (by positivity)).mpr (by linarith)
  refine ⟨hb, ?_⟩
  rw [hc]
  nlinarith [mul_pos ht (show 0 < 2 - 8*t by linarith)]
  -- END PROOF

end LeanLibrary.OutwardCaps
