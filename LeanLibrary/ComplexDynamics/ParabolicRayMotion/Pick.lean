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

theorem relative_endpoint {n : ℕ} {P Z : ℂ → ℂ} {u : ℂ} {t : ℝ} (hn : 0 < n)
    (hc : P (t:ℂ) ∈ interior mandelbrotSet) (hu : periodicDirection n u)
    (h : ∀ y, landsAt (P t) u y → IsPeriodicPt (quadraticMap (P t)) n y → y-Z t = 0) :
    landsAt (P t) u (Z t) := by
  -- BEGIN PROOF
  obtain ⟨y, hy, hp⟩ := lands_periodic (interior_subset hc) hu.1 hn hu.2
  have he := sub_eq_zero.mp (h y hy hp)
  rwa [he] at hy
  -- END PROOF

end LeanLibrary.ParabolicRayMotion
