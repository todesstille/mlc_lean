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

theorem map_to_set {n q : ℕ} {c x : ℂ} {P Z : ℂ → ℂ} (h : RepellingApproach n q c x P Z) :
    Tendsto (fun t : ℝ => P (t:ℂ)) (𝓝[>] 0) (𝓝[mandelbrotSet] c) ∧
    Tendsto (fun t : ℝ => (t,Z (t:ℂ))) (𝓝[>] 0) (𝓝 (0,x)) := by
  -- BEGIN PROOF
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨real_parameter_limit h.param h.base, ?_⟩, ?_⟩
  · exact h.enters.mono fun _ ht => interior_subset (locus_interior n ht)
  · exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (real_parameter_limit h.mark h.start)
  -- END PROOF

end LeanLibrary.PersistentSegment
