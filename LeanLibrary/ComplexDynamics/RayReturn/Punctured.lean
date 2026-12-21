module

public import LeanLibrary.ComplexDynamics.RayReturn.Defs

public section

namespace LeanLibrary.RayReturn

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

theorem tendsto_landing_ne {g : ℂ → ℂ} {x u : ℂ} (hx : Lands g u x)
    (hne : ∀ t : ℝ, 0 < t → dynRay g u t ≠ x) :
    Tendsto (dynRay g u) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
  -- BEGIN PROOF
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact tendsto_nhdsWithin_iff.mpr ⟨hx, hp.mono hne⟩
  -- END PROOF

end LeanLibrary.RayReturn
