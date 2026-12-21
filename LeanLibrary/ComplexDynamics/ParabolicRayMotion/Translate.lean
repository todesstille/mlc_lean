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

theorem relative_arc {n : ℕ} {P Z : ℂ → ℂ} {t : ℝ} {u : ℂ}
    (hc : P (t:ℂ) ∈ mandelbrotSet) (hu : periodicDirection n u) :
    ContinuousOn (relativeRay P Z u t) (Ioi 0) ∧
    follows (movingMap n P Z t) (relativeRay P Z u t) (2^n) := by
  -- BEGIN PROOF
  obtain ⟨hc', hf⟩ := periodic_arc hc hu.1 hu.2
  exact ⟨hc'.sub continuousOn_const, translate_follows (z := Z (t : ℂ)) hf⟩
  -- END PROOF

end LeanLibrary.ParabolicRayMotion
