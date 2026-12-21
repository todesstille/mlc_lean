module

public import LeanLibrary.ComplexDynamics.PeriodicFiber.Defs

public section

namespace LeanLibrary.PeriodicFiber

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
open LeanLibrary.CompactAccess
open LeanLibrary.PrimaryPortrait

theorem limit_gap {s : ℕ → ℕ} {u w : ℂ} {i j : ℕ} {δ : ℝ} (hs : StrictMono s)
    (hi : Tendsto (fun n => squareIter (s n) (squareIter i u)) atTop (𝓝 (squareIter i w)))
    (hj : Tendsto (fun n => squareIter (s n) (squareIter j u)) atTop (𝓝 (squareIter j w)))
    (he : ∀ᶠ n : ℕ in atTop, δ ≤ dist (squareIter n (squareIter i u))
      (squareIter n (squareIter j u))) : δ ≤ dist (squareIter i w) (squareIter j w) := by
  -- BEGIN PROOF
  exact ge_of_tendsto (hi.dist hj) (hs.tendsto_atTop.eventually he)
  -- END PROOF

end LeanLibrary.PeriodicFiber
