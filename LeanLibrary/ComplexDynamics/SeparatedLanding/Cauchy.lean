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

theorem ray_cauchy {g : ℂ → ℂ} (h : uniformTails g) {u : ℂ} (hu : ‖u‖ = 1) :
    Cauchy (Filter.map (dynRay g u) (𝓝[>] (0 : ℝ))) := by
  -- BEGIN PROOF
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨T, hT, ht⟩ := h (ε / 2) (by positivity)
  have he : ε / 2 < ε := by linarith
  refine ⟨dynRay g u '' Ioo 0 T, image_mem_map (Ioo_mem_nhdsGT hT), ?_⟩
  rintro _ ⟨t, htm, rfl⟩ _ ⟨s, hsm, rfl⟩
  rcases le_total t s with hle | hle
  · exact (ht u hu t s htm.1 hle hsm.2).trans_lt he
  · rw [dist_comm]
    exact (ht u hu s t hsm.1 hle htm.2).trans_lt he
  -- END PROOF

end LeanLibrary.SeparatedLanding
