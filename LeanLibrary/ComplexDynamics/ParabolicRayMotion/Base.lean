module

public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Defs

public section

namespace LeanLibrary.ParabolicRayMotion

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
open LeanLibrary.PersistentSegment

theorem base_arc_data {n q : ℕ} {c x u : ℂ} {P Z : ℂ → ℂ}
    (h : RepellingApproach n q c x P Z) (hc : c ∈ mandelbrotSet)
    (hu : periodicDirection n u) (hl : landsAt c u x) :
    ContinuousOn (relativeRay P Z u 0) (Ioi 0) ∧
    follows (movingMap n P Z 0) (relativeRay P Z u 0) (2^n) ∧
    Tendsto (relativeRay P Z u 0) (𝓝[>] 0) (𝓝 0) := by
  -- BEGIN PROOF
  have he : relativeRay P Z u 0 = fun t => dynRay (seriesAt c) u t - x :=
    funext (initial_translation h)
  obtain ⟨hcont, hf⟩ := periodic_arc hc hu.1 hu.2
  rw [he]
  refine ⟨hcont.sub continuousOn_const, ?_, ?_⟩
  · have hm : movingMap n P Z 0 = fun v => (quadraticMap c)^[n] (x + v) - x := by
      funext v
      simp only [movingMap, h.base, h.start]
    rw [hm]
    exact translate_follows hf
  · have hlim : Tendsto (dynRay (seriesAt c) u) (𝓝[>] (0 : ℝ)) (𝓝 x) := hl
    simpa only [sub_self] using hlim.sub_const x
  -- END PROOF

end LeanLibrary.ParabolicRayMotion
