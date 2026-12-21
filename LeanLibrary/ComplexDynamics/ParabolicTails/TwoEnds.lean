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

theorem two_ends {g : ℂ → ℂ} {c : ℂ} {t s : ℕ → ℝ} {u : ℕ → ℂ}
    (ht : ∃ x ∈ juliaBoundary c, ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (endSequence g u t ∘ r) atTop (𝓝 x))
    (hs : ∀ r : ℕ → ℕ, StrictMono r → ∃ y ∈ juliaBoundary c, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (endSequence g (u ∘ r) (s ∘ r) ∘ j) atTop (𝓝 y)) :
    ∃ x ∈ juliaBoundary c, ∃ y ∈ juliaBoundary c, ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (endSequence g u t ∘ r) atTop (𝓝 x) ∧ Tendsto (endSequence g u s ∘ r) atTop (𝓝 y) := by
  -- BEGIN PROOF
  obtain ⟨x, hx, r, hr, hlim⟩ := ht
  obtain ⟨y, hy, j, hj, hlim'⟩ := hs r hr
  exact ⟨x, hx, y, hy, r ∘ j, hr.comp hj, hlim.comp hj.tendsto_atTop, hlim'⟩
  -- END PROOF

end LeanLibrary.ParabolicTails
