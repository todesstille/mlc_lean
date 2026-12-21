module

public import LeanLibrary.ComplexDynamics.CompactAccess.Defs

public section

namespace LeanLibrary.CompactAccess

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle

theorem separate_eventually {u v : ℂ} {δ : ℝ} (hn : u ≠ v)
    (he : ∀ n : ℕ, dist (squareIter n u) (squareIter n v) < δ →
      (3/2:ℝ)^n * dist u v ≤ dist (squareIter n u) (squareIter n v)) :
    ∀ᶠ n : ℕ in atTop, δ ≤ dist (squareIter n u) (squareIter n v) := by
  -- BEGIN PROOF
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 / 2 by norm_num)
  have hl := hpow.atTop_mul_const (dist_pos.mpr hn)
  have hlarge : ∀ᶠ n : ℕ in atTop, δ < (3 / 2 : ℝ)^n * dist u v :=
    hl (eventually_gt_atTop δ)
  filter_upwards [hlarge] with n hδ
  exact le_of_not_gt fun hlt => (not_lt_of_ge (he n hlt)) (hlt.trans hδ)
  -- END PROOF

end LeanLibrary.CompactAccess
