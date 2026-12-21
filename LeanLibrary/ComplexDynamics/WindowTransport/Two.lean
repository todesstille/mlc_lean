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

theorem transport_both {c d z : ℂ} {g f : ℂ → ℂ} {a b : ℝ} {w : ℝ}
    (hg : ExteriorChart c g) (hf : ExteriorChart d f)
    (ht : ∀ {i j : ℝ} {a' b' : ℂ → ℂ} {c' : ℂ}, ExteriorChart c' a' →
      externalPoint a' z ∈ angularWindow a' i j → externalPoint b' z ∈ angularWindow b' i j) :
    externalPoint g z ∈ twoWindows g a b w ↔ externalPoint f z ∈ twoWindows f a b w := by
  -- BEGIN PROOF
  constructor
  · rintro (ha | hb)
    · exact Or.inl (ht hg ha)
    · exact Or.inr (ht hg hb)
  · rintro (ha | hb)
    · exact Or.inl (ht hf ha)
    · exact Or.inr (ht hf hb)
  -- END PROOF

end LeanLibrary.WindowTransport
