module

public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Defs

public section

namespace LeanLibrary.ZeroRayLanding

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.RayQuadrant
open LeanLibrary.PeriodicLanding
open LeanLibrary.RayReturn

theorem landing_lower {g : ℂ → ℂ} {b : ℂ} (hl : Lands g 1 b)
    (hs : ∀ t : ℝ, 0 < t → fourth (dynRay g 1 t)) :
    b.im ≤ 0 := by
  -- BEGIN PROOF
  have hi : Tendsto (fun t => (dynRay g 1 t).im) (𝓝[>] (0 : ℝ)) (𝓝 b.im) :=
    (Complex.continuous_im.tendsto b).comp hl
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact le_of_tendsto hi (ht.mono fun t ht' => (hs t ht').2.le)
  -- END PROOF

end LeanLibrary.ZeroRayLanding
