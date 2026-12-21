module

public import LeanLibrary.ComplexDynamics.PersistentSegment.Defs

public section

namespace LeanLibrary.PersistentSegment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier
open LeanLibrary.BackwardHeight
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.CompactRayArc
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ExternalSeries
open LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalEscape LeanLibrary.ClosedRay

theorem positive_tube {q : ℕ} {K : ℝ} {x A : ℂ} {B : Set ℂ}
    (hb : IsCompact B) (hi : ∀ z ∈ B, 0 < petalScore q A K 0 (z-x)) :
    ∃ V : Set ℂ, IsOpen V ∧ B ⊆ V ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (0,x), ∀ z ∈ V, 0 < petalScore q A K p.1 (z-p.2) := by
  -- BEGIN PROOF
  let f : (ℝ × ℂ) × ℂ → ℝ := fun w => petalScore q A K w.1.1 (w.2 - w.1.2)
  have hc : Continuous f :=
    (score_continuous q A K).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.sub (continuous_snd.comp continuous_fst)))
  have ho : IsOpen {w | 0 < f w} := isOpen_lt continuous_const hc
  have hs : ({(0, x)} : Set (ℝ × ℂ)) ×ˢ B ⊆ {w | 0 < f w} := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hp' : p = (0, x) := Set.mem_singleton_iff.mp hp
    subst p
    exact hi z hz
  obtain ⟨U, V, hu, hv, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hb ho hs
  refine ⟨V, hv, hV, ?_⟩
  filter_upwards [hu.mem_nhds (hU (mem_singleton (0, x)))] with p hp z hz
  exact hUV (show (p, z) ∈ U ×ˢ V from ⟨hp, hz⟩)
  -- END PROOF

end LeanLibrary.PersistentSegment
