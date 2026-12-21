module

public import LeanLibrary.ComplexDynamics.ParabolicWake.Defs

public section

namespace LeanLibrary.ParabolicWake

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
open LeanLibrary.ParabolicRayMotion
open LeanLibrary.CharacteristicGap LeanLibrary.GapParameters LeanLibrary.GapComponent
open LeanLibrary.CommonParameterTip LeanLibrary.RepellingOrbitTips LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.ParameterRays LeanLibrary.RationalLanding LeanLibrary.ParabolicAccessPeriod

theorem path_in_closure {m : ℕ} {a b : ℝ} {r c : ℂ} {P : ℂ → ℂ} (h : WakeData a b m r)
    (hc : c ∈ mandelbrotSet) (ht : Tendsto (fun t : ℝ => P (t:ℂ)) (𝓝[>] 0) (𝓝 c))
    (hf : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ interior mandelbrotSet ∧
      MarkedPair (P t) (direction a) (direction b) (m+1)) : c ∈ closedWake a b r := by
  -- BEGIN PROOF
  refine ⟨hc, mem_closure_of_tendsto ht ?_⟩
  exact hf.mono fun _ h' => (marked_wake_iff h (interior_subset h'.1)).2 h'.2
  -- END PROOF

end LeanLibrary.ParabolicWake
