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

theorem radial_distance {u : ℂ} {t ρ : ℝ} (hu : ‖u‖ = 1) (ht : t < ρ) :
    dist (radialIn u ρ) (radialIn u t) = ρ-t := by
  -- BEGIN PROOF
  rw [dist_eq_norm, radialIn, radialIn, ← sub_mul, ← Complex.ofReal_sub]
  rw [norm_mul, Complex.norm_real, hu, mul_one, Real.norm_eq_abs]
  rw [abs_of_neg (by linarith : 1 - ρ - (1 - t) < 0)]
  ring
  -- END PROOF

end LeanLibrary.RadialOscillation
