module

public import LeanLibrary.ComplexDynamics.ReturnMembership.Defs

public section

namespace LeanLibrary.ReturnMembership

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.RayAvoidance
open LeanLibrary.ClosedRay LeanLibrary.CharacteristicGap LeanLibrary.InnerDirections LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn LeanLibrary.GapParameters LeanLibrary.AngularWindows LeanLibrary.QuadraticDegree
open LeanLibrary.MovingReturnBoundary
open LeanLibrary.SectorExterior LeanLibrary.ParameterRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ExteriorWitness
open LeanLibrary.SectorCoordinates
open LeanLibrary.WindowTransport
open LeanLibrary.ReturnBoundary LeanLibrary.ProperComponent
open LeanLibrary.DiskRadical

theorem buffer_transfer {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    {K : Set ℂ} {z : ℂ} {Z : ℂ → ℂ}
    (h : MarkedReturn c a b m x y U)
    (hk : IsCompact K) (hd : Disjoint K (frontier U)) (hz : z ∈ puncturedBall)
    (ha : ContinuousAt Z c) (hi : K ∈ 𝓝 (Z c)) (he : K ∈ 𝓝 (externalPoint (seriesAt c) z)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, Z d ∈ K ∧ externalPoint (seriesAt d) z ∈ K ∧
      ∀ v w : ℂ, ∀ V : Set ℂ, MarkedReturn d a b m v w V → Disjoint K (frontier V) := by
  -- BEGIN PROOF
  have hZ : ∀ᶠ d in 𝓝[mandelbrotSet] c, Z d ∈ K :=
    ha.continuousWithinAt.tendsto.eventually hi
  exact hZ.and ((external_neighborhood h.gap.landing.parameter hz he).and (boundary_motion h hk hd))
  -- END PROOF

end LeanLibrary.ReturnMembership
