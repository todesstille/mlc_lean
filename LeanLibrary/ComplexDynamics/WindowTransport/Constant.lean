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

theorem same_membership {K V : Set ℂ} {z w : ℂ} (hc : IsConnected K) (ho : IsOpen V)
    (hd : Disjoint K (frontier V)) (hz : z ∈ K) (hw : w ∈ K) : z ∈ V ↔ w ∈ V := by
  -- BEGIN PROOF
  exact ⟨fun hz' => side_enters hc.isPreconnected ho hd ⟨z, hz, hz'⟩ hw,
    fun hw' => side_enters hc.isPreconnected ho hd ⟨w, hw, hw'⟩ hz⟩
  -- END PROOF

end LeanLibrary.WindowTransport
