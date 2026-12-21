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

theorem cap_depth {u : ℂ} {t ρ : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t)
    (hp : 0 < ρ) (hr : ρ < 1) :
    radialIn u ρ ∈ capArc (capCenter u t) (t+ρ) ∧ u ∈ ball (capCenter u t) (t+ρ) := by
  -- BEGIN PROOF
  refine ⟨⟨(radial_arc hu hp hr).1.1, mem_sphere.mpr ?_⟩, mem_ball.mpr ?_⟩
  · have he : radialIn u ρ - capCenter u t = ((-(t + ρ) : ℝ) : ℂ) * u := by
      simp only [radialIn, capCenter, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_one]
      ring
    rw [dist_eq_norm, he, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos (add_pos ht hp)]
  · have he : u - capCenter u t = -((t : ℝ) : ℂ) * u := by
      simp only [capCenter, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [dist_eq_norm, he, norm_mul, norm_neg, hu, mul_one, Complex.norm_of_nonneg ht.le]
    linarith
  -- END PROOF

end LeanLibrary.OutwardCaps
