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

theorem replace_by_exterior {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    {K : Set ℂ} {z w : ℂ} (h : MarkedReturn c a b m x y U)
    (hc : IsConnected K) (hd : Disjoint K (frontier U))
    (hz : z ∈ K) (hw : w ∈ K) :
    z ∉ frontier U ∧ (z ∈ closure U ↔ w ∈ U) := by
  -- BEGIN PROOF
  have hn := Set.disjoint_left.mp hd hz
  have ho := h.piece.degree.source
  have hmem : z ∈ closure U ↔ z ∈ U := by
    refine ⟨?_, fun hzU => subset_closure hzU⟩
    intro hcl
    by_contra hU
    exact hn (ho.frontier_eq.symm ▸ ⟨hcl, hU⟩)
  exact ⟨hn, hmem.trans (same_membership hc ho hd hz hw)⟩
  -- END PROOF

end LeanLibrary.ReturnMembership
