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

theorem wake_from_mark {m : ℕ} {a b : ℝ} {c x d : ℂ} {g : ℂ → ℂ}
    (h : CharacteristicGap c g x a b m) (hd : d ∈ mandelbrotSet)
    (hp : MarkedPair d (direction a) (direction b) (m+1)) :
    ∃ r, WakeData a b m r := by
  -- BEGIN PROOF
  have hoff :=
    marked_off_tips hd (Nat.succ_pos m) (period_of_return h.leftReturn)
      (period_of_return h.rightReturn) hp
  obtain ⟨y, hl, hr, he⟩ := hp
  have hg := gap_at_mark h hd hl hr he
  obtain ⟨r, htip, _⟩ := common_parameter_tip hg hoff
  exact ⟨r, htip.1, htip.2, d, y, seriesAt d, hg, hoff⟩
  -- END PROOF

end LeanLibrary.ParabolicWake
