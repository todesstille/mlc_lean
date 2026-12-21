module

public import LeanLibrary.ComplexDynamics.CircularCuts.Defs

public section

namespace LeanLibrary.CircularCuts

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

theorem radial_arc {u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t) (hs : t < 1) :
    radialIn u t ∈ capArc u t ∧ ‖radialIn u t‖ = 1-t := by
  -- BEGIN PROOF
  have hn : ‖radialIn u t‖ = 1 - t := by
    rw [radialIn, norm_mul, hu, mul_one, Complex.norm_of_nonneg (sub_nonneg.mpr hs.le)]
  refine ⟨⟨mem_ball_zero_iff.mpr (hn.trans_lt (sub_lt_self _ ht)), ?_⟩, hn⟩
  apply mem_sphere.mpr
  rw [dist_eq_norm]
  have he : radialIn u t - u = -(t : ℂ) * u := by
    rw [radialIn, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he, norm_mul, norm_neg, hu, mul_one, Complex.norm_of_nonneg ht.le]
  -- END PROOF

end LeanLibrary.CircularCuts
