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

theorem external_neighborhood {c z : ℂ} {K : Set ℂ} (hc : c ∈ mandelbrotSet) (hz : z ∈ puncturedBall)
    (hk : K ∈ 𝓝 (externalPoint (seriesAt c) z)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, externalPoint (seriesAt d) z ∈ K := by
  -- BEGIN PROOF
  have hcont : Continuous (fun d : ℂ => (d, z)) := continuous_id.prodMk continuous_const
  have hm : MapsTo (fun d : ℂ => (d, z)) mandelbrotSet (mandelbrotSet ×ˢ puncturedBall) :=
    fun _ hd => ⟨hd, hz⟩
  have ht := (continuous_externalAt (c, z) ⟨hc, hz⟩).comp (f := fun d : ℂ => (d, z))
    hcont.continuousAt.continuousWithinAt hm
  exact ht.tendsto.eventually hk
  -- END PROOF

end LeanLibrary.WindowTransport
