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

theorem relative_limit {n : ℕ} {P Z : ℂ → ℂ} {t : ℝ} {u y : ℂ}
    (hl : landsAt (P t) u y) (hy : IsPeriodicPt (quadraticMap (P t)) n y) :
    Tendsto (relativeRay P Z u t) (𝓝[>] 0) (𝓝 (y-Z t)) ∧
    movingMap n P Z t (y-Z t) = y-Z t := by
  -- BEGIN PROOF
  have ht : Tendsto (dynRay (seriesAt (P t)) u) (𝓝[>] (0 : ℝ)) (𝓝 y) := hl
  refine ⟨ht.sub tendsto_const_nhds, ?_⟩
  rw [movingMap, add_sub_cancel, hy.eq]
  -- END PROOF

end LeanLibrary.ParabolicRayMotion
