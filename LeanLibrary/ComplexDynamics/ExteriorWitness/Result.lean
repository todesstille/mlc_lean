module

public import LeanLibrary.ComplexDynamics.ExteriorWitness.Finite
public import LeanLibrary.ComplexDynamics.ExteriorWitness.Witness
public import LeanLibrary.ComplexDynamics.ExteriorWitness.Escape
public import LeanLibrary.ComplexDynamics.ExteriorWitness.Path
public import LeanLibrary.ComplexDynamics.ExteriorWitness.Thicken
public import LeanLibrary.ComplexDynamics.ExteriorWitness.Filled

public section
noncomputable section

namespace LeanLibrary.ExteriorWitness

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

theorem exterior_buffer {c x y z : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) (hz : z ∉ frontier U) :
    ∃ w ∈ outside c, ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Disjoint K (frontier U) ∧ K ∈ 𝓝 z ∧ K ∈ 𝓝 w := by
  obtain ⟨hk,hn⟩ := filled_properties h.gap.landing.left
  have he : (frontier U ∩ filled c).Finite := by
    rw [filled_tips h.gap h.piece]
    exact (Set.finite_singleton y).insert x
  have hp := finite_plane he
  obtain ⟨w,hw,ha⟩ := piece_escapes isClosed_frontier hk hn hz
    (fun _ ho hc hi hd => not_inside ho hc hp hi hd)
  have hz' := mem_connectedComponentIn (show z ∈ (frontier U)ᶜ from hz)
  have ho : IsOpen (connectedComponentIn (frontier U)ᶜ z) :=
    isClosed_frontier.isOpen_compl.connectedComponentIn
  obtain ⟨L,hl,hc,hi,hz'',hw'⟩ :=
    compact_path ho ⟨⟨z,hz'⟩,isPreconnected_connectedComponentIn⟩ hz' hw
  obtain ⟨K,hK,hs,hh,h1,h2⟩ := path_buffer ho hl hc hi hz'' hw'
  exact ⟨w,outside_iff.mpr ha,K,hK,hs,Set.disjoint_left.mpr
    (fun _ hg => connectedComponentIn_subset _ _ (hh hg)),h1,h2⟩

end LeanLibrary.ExteriorWitness
