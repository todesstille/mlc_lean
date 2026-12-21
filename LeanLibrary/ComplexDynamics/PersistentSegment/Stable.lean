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

theorem move_arc {s D : ℝ} {c u : ℂ} {P : ℂ → ℂ} {V : Set ℂ}
    (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hs : 0 < s)
    (hp : Tendsto (fun t : ℝ => P (t:ℂ)) (𝓝[>] 0) (𝓝[mandelbrotSet] c))
    (ho : IsOpen V) (hi : dynRay (seriesAt c) u '' Icc s (D*s) ⊆ V) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc s (D*s), dynRay (seriesAt (P t)) u r ∈ V := by
  -- BEGIN PROOF
  have hpos : Icc s (D * s) ⊆ Ioi 0 := fun _ hr => hs.trans_le hr.1
  exact hp.eventually (arc_stability hu hc isCompact_Icc hpos ho
    (fun _ hr => hi (mem_image_of_mem _ hr)))
  -- END PROOF

end LeanLibrary.PersistentSegment
