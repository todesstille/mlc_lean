module

public import LeanLibrary.ComplexDynamics.MultiplierComparison.Defs

public section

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

theorem pass_to_limit {f g : ℂ → ℂ} {γ : ℝ → ℂ} {x : ℂ} {C A B : ℝ}
    (ht : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] x))
    (hf : Tendsto (jumpRatio f x) (𝓝[≠] x) (𝓝 A))
    (hg : Tendsto (jumpRatio g x) (𝓝[≠] x) (𝓝 B))
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), jumpRatio f x (γ t) ≤ C * jumpRatio g x (γ t)) :
    A ≤ C * B := by
  -- BEGIN PROOF
  exact le_of_tendsto_of_tendsto (hf.comp ht) ((hg.comp ht).const_mul C) he
  -- END PROOF

end LeanLibrary.MultiplierComparison
