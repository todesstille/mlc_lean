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

theorem neutral_exclusion {m : ℕ} {a b : ℝ} {r c x : ℂ} (h : WakeData a b m r)
    (hc : c ∈ mandelbrotSet) (hl : landsAt c (direction a) x) (hx : UnitTime c x (m+1)) :
    c ∉ openWake a b r := by
  -- BEGIN PROOF
  intro hw
  obtain ⟨y, hy, _, hr⟩ := (marked_wake_iff h hc).mp hw
  have he := landing_unique hy hl
  have hv : deriv ((quadraticMap c)^[m + 1]) x = 1 := hx.2.2
  rw [he, hv, norm_one] at hr
  exact (lt_irrefl _ hr)
  -- END PROOF

end LeanLibrary.ParabolicWake
