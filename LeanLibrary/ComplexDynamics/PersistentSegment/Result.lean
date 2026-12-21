module

public import LeanLibrary.ComplexDynamics.PersistentSegment.Tube
public import LeanLibrary.ComplexDynamics.PersistentSegment.Compact
public import LeanLibrary.ComplexDynamics.PersistentSegment.Move
public import LeanLibrary.ComplexDynamics.PersistentSegment.Stable
public import LeanLibrary.ComplexDynamics.PersistentSegment.Start

public section
noncomputable section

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

theorem persistent_segment {n q : ℕ} {P Z : ℂ → ℂ} {c x u A : ℂ} {K s D : ℝ}
    (h : RepellingApproach n q c x P Z) (hc : c ∈ mandelbrotSet)
    (hu : ‖u‖ = 1) (hs : 0 < s)
    (hi : ∀ r ∈ Icc s (D*s), 0 < petalScore q A K 0 (relativeRay P Z u 0 r)) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc s (D*s), 0 < petalScore q A K t (relativeRay P Z u t r) := by
  obtain ⟨hp,hz⟩ := map_to_set h
  have he : ∀ z ∈ dynRay (seriesAt c) u '' Icc s (D*s), 0 < petalScore q A K 0 (z-x) := by
    rintro _ ⟨r,hr,rfl⟩
    rw [← initial_translation (u := u) h]
    exact hi r hr
  obtain ⟨V,ho,hv,ht⟩ := positive_tube (segment_compact hc hu hs) he
  filter_upwards [move_arc hc hu hs hp ho hv,hz.eventually ht] with t ha hb
  exact fun r hr => hb _ (ha r hr)

end LeanLibrary.PersistentSegment
