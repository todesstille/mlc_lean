module

public import LeanLibrary.ComplexDynamics.MultiplierComparison.Slope
public import LeanLibrary.ComplexDynamics.MultiplierComparison.Limit
public import LeanLibrary.ComplexDynamics.MultiplierComparison.Inequality
public import LeanLibrary.ComplexDynamics.MultiplierComparison.Iterate
public import LeanLibrary.ComplexDynamics.MultiplierComparison.Comparison
public import LeanLibrary.ComplexDynamics.MultiplierComparison.Derivative
public import LeanLibrary.ComplexDynamics.MultiplierComparison.Julia

public section
noncomputable section

namespace LeanLibrary.MultiplierComparison

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk
open LeanLibrary.RayOmission
open LeanLibrary.RayReturn

variable {f g : ℂ → ℂ} {γ : ℝ → ℂ} {C : ℝ} {x a c u : ℂ} {m p : ℕ}

theorem pointwise_comparison (hd : HasDerivAt f a x) (hx : f x = x)
    (ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] x))
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f (γ t) - γ t‖ ≤ C * ‖f^[m] (γ t) - γ t‖) :
    ‖a - 1‖ ≤ C * ‖a^m - 1‖ := by
  obtain ⟨hi,hdi⟩ := iterated_derivative hd hx m
  exact pass_to_limit ht (ratio_limit hd (ratio_slope hx)) (ratio_limit hdi (ratio_slope hi))
    (he.mono (fun _ hw => ratio_inequality x hw))

theorem multiple_comparison (h : ExteriorChart c g) (hu : ‖u‖ = 1)
    (hp : 0 < p) (he : squareIter p u = u) (hx : Lands g u x) (hm : 2 ≤ m) :
    ‖deriv ((quadraticMap c)^[p]) x - 1‖ ≤
      probeCost (2^p) * ‖(deriv ((quadraticMap c)^[p]) x)^m - 1‖ :=
  pointwise_comparison (return_derivative c x p)
    (endpoint_fixed h.toExternalSeries hu he hx) (punctured_limit h.toExternalSeries hu hx)
    (ray_return_bound h hu hp he hm)

end LeanLibrary.MultiplierComparison
