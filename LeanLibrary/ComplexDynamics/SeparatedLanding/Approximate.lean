module

public import LeanLibrary.ComplexDynamics.SeparatedLanding.Defs

public section

namespace LeanLibrary.SeparatedLanding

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
open LeanLibrary.ExternalEscape

theorem trace_bound {g : ℂ → ℂ} {u x : ℂ} {T ε t : ℝ} (h : smallTail g T ε)
    (hu : ‖u‖ = 1) (hl : Lands g u x) (ht : 0 < t) (hs : t < T) :
    dist x (dynRay g u t) ≤ ε := by
  -- BEGIN PROOF
  have hlim : Tendsto (fun s => dist (dynRay g u s) (dynRay g u t))
      (𝓝[>] (0 : ℝ)) (𝓝 (dist x (dynRay g u t))) :=
    Filter.Tendsto.dist hl tendsto_const_nhds
  apply le_of_tendsto hlim
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t := nhdsWithin_le_nhds (gt_mem_nhds ht)
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hpos, hlt] with s hzero hst
  exact h u hu s t hzero hst.le hs
  -- END PROOF

end LeanLibrary.SeparatedLanding
