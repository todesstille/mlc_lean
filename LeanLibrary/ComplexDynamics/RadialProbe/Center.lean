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

theorem center_norm {u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t) :
    1 ≤ ‖capCenter u t‖ := by
  -- BEGIN PROOF
  rw [capCenter, norm_mul, hu, mul_one, Complex.norm_of_nonneg (by linarith : 0 ≤ 1+t)]
  linarith
  -- END PROOF

end LeanLibrary.RadialProbe
