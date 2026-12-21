module

public import LeanLibrary.ComplexDynamics.FirstArcImages.Defs

public section

namespace LeanLibrary.FirstArcImages

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation

theorem arc_connected {g : ℂ → ℂ} {c u : ℂ} {t s : ℝ} (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (ht : 0 < t) (hs : t ≤ s) :
    IsPreconnected (rayArc g u t s) ∧ dynRay g u t ∈ rayArc g u t s ∧
      dynRay g u s ∈ rayArc g u t s := by
  -- BEGIN PROOF
  have hc : ContinuousOn (dynRay g u) (Icc t s) :=
    (ray_data h hu).1.mono fun _ hz => ht.trans_le hz.1
  exact ⟨isPreconnected_Icc.image _ hc, mem_image_of_mem _ ⟨le_rfl, hs⟩,
    mem_image_of_mem _ ⟨hs, le_rfl⟩⟩
  -- END PROOF

end LeanLibrary.FirstArcImages
