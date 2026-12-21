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

theorem gap_parameters {q m : ℕ} {a b : ℝ} {c x : ℂ} {P Z : ℂ → ℂ}
    (h : CharacteristicGap c (seriesAt c) x a b m)
    (hp : RepellingApproach (m+1) q c x P Z) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ interior mandelbrotSet ∧
      MarkedPair (P t) (direction a) (direction b) (m+1) := by
  -- BEGIN PROOF
  have hl := radial_landing hp h.landing.parameter (period_of_return h.leftReturn) h.landing.left.landing
  have hr := radial_landing hp h.landing.parameter (period_of_return h.rightReturn) h.landing.right.landing
  filter_upwards [expanding_parameters hp, hl, hr] with t ht htL htR
  exact ⟨ht.1, Z t, htL, htR, ht.2.2⟩
  -- END PROOF

end LeanLibrary.ParabolicWake
