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

theorem eventual_images {g : ℂ → ℂ} {c : ℂ} {ε : ℝ} {t s T : ℕ → ℝ} {u : ℕ → ℂ}
    (h : ExternalSeries c g) (he : 0 < ε) (hl : Tendsto T atTop (𝓝 0))
    (ha : ∀ i, FirstArc g ε (T i) (u i) (t i) (s i)) (k : ℕ) :
    ∀ᶠ i in atTop, smallImages c (rayArc g (u i) (t i) (s i)) k ε := by
  -- BEGIN PROOF
  obtain ⟨B, hB, hsmall⟩ := first_images h he k
  exact (hl.eventually_lt tendsto_const_nhds hB).mono fun i hi => hsmall (ha i) hi
  -- END PROOF

end LeanLibrary.ParabolicTails
