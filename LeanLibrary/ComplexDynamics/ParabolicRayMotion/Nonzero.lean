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

theorem base_never_zero {n q : ℕ} {c x u : ℂ} {P Z : ℂ → ℂ}
    (h : RepellingApproach n q c x P Z) (hc : c ∈ mandelbrotSet)
    (hu : ‖u‖ = 1) (hl : landsAt c u x) : ∀ s : ℝ, 0 < s → relativeRay P Z u 0 s ≠ 0 := by
  -- BEGIN PROOF
  have hchart := chosen_chart hc
  have hx := end_inside (show RayEnd c (seriesAt c) u x from ⟨hchart, hu, hl⟩)
  intro s hs
  rw [initial_translation h s]
  apply sub_ne_zero.mpr
  intro he
  have hout : dynRay (seriesAt c) u s ∉ filled c :=
    outside_iff.mp (hchart.bijective.mapsTo (ray_arg hu hs).1)
  exact hout (he.symm ▸ hx)
  -- END PROOF

end LeanLibrary.ParabolicRayMotion
