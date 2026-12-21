module

public import LeanLibrary.ComplexDynamics.ParabolicTails.Defs

public section

namespace LeanLibrary.ParabolicTails

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit

theorem end_cluster {g : ℂ → ℂ} {c : ℂ} {t : ℕ → ℝ} {u : ℕ → ℂ} (h : ExternalSeries c g)
    (hu : ∀ i, ‖u i‖ = 1) (ht : ∀ i, 0 < t i) (hl : Tendsto t atTop (𝓝 0)) :
    ∃ x ∈ juliaBoundary c, ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (endSequence g u t ∘ r) atTop (𝓝 x) := by
  -- BEGIN PROOF
  have ha := radii_approach hu ht hl
  obtain ⟨r, f, hf⟩ := cluster_exists h ha right_properties.1
  exact ⟨f 1, cluster_range h ha hf right_properties.2.2, r, hf.increasing, cluster_center hf⟩
  -- END PROOF

end LeanLibrary.ParabolicTails
