module

public import LeanLibrary.ComplexDynamics.RegularRayLift.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayAvoidance

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants

def endTrace (c u x : ℂ) := insert x (dynRay (seriesAt c) u '' Ioi 0)

def Avoidance (c u x : ℂ) :=
  ∀ K : Set ℂ, IsCompact K → Disjoint K (endTrace c u x) →
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ y, landsAt d u y → Disjoint K (endTrace d u y)

end LeanLibrary.RayAvoidance
