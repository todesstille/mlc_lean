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

theorem pull_powers {S : Set ℂ} {δ : ℝ} (hp : pullsClose S δ)
    (hm : MapsTo (fun z : ℂ => z^2) S S)
    {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) (n : ℕ)
    (hd : dist (squareIter n u) (squareIter n v) < δ) :
    (3/2:ℝ)^n * dist u v ≤ dist (squareIter n u) (squareIter n v) := by
  -- BEGIN PROOF
  induction n with
  | zero => simp [squareIter]
  | succ n ih =>
      rw [square_succ n u, square_succ n v] at hd ⊢
      have hstep := hp _ (invariant_iterate hm hu n) _ (invariant_iterate hm hv n) hd
      have hdist : dist (squareIter n u) (squareIter n v) < δ := by
        linarith [hstep.trans_lt hd, dist_nonneg (x := squareIter n u) (y := squareIter n v)]
      calc
        (3/2 : ℝ)^(n+1) * dist u v = (3/2 : ℝ) * ((3/2 : ℝ)^n * dist u v) := by
          rw [pow_succ]
          ring
        _ ≤ (3/2 : ℝ) * dist (squareIter n u) (squareIter n v) :=
          mul_le_mul_of_nonneg_left (ih hdist) (by norm_num)
        _ ≤ _ := hstep
  -- END PROOF

end LeanLibrary.CompactAccess
