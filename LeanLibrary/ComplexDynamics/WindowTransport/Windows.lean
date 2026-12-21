module

public import LeanLibrary.ComplexDynamics.WindowTransport.Defs

public section

namespace LeanLibrary.WindowTransport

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
open LeanLibrary.DiskRadical

theorem in_by_windows {c x y z : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) (hz : z ∈ puncturedBall) :
    externalPoint (seriesAt c) z ∈ U ↔
      externalPoint (seriesAt c) z ∈ twoWindows (seriesAt c) a b ((b-a)/(2:ℝ)^(m+1)) := by
  -- BEGIN PROOF
  rw [← h.piece.windows]
  exact ⟨fun hU => ⟨hU, h.gap.landing.left.chart.bijective.mapsTo hz⟩, fun hU => hU.1⟩
  -- END PROOF

end LeanLibrary.WindowTransport
