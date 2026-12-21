module

public import LeanLibrary.ComplexDynamics.TransportProjection.Boundary
public import LeanLibrary.ComplexDynamics.TransportProjection.Components
public import LeanLibrary.ComplexDynamics.TransportProjection.Inside
public import LeanLibrary.ComplexDynamics.TransportProjection.Outside
public import LeanLibrary.ComplexDynamics.TransportProjection.Critical

public section
noncomputable section

namespace LeanLibrary.TransportProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide

variable {g : ℂ → ℂ} {c x y : ℂ} {U V S T : Set ℂ}

theorem transport_critical (hu : Room c U) (hs : Room c S) (ht : Room c T)
    (hm : MapsTo (quadraticMap c) U S) (hc : c ∈ T) (hg : Gate c g U 0 x) :
    Faces c g S T (quadraticMap c x) := by
  obtain ⟨u,v,d,h,hd,he,hi,_⟩ := critical_projection hg
  obtain ⟨a,ha⟩ := hu.connected.nonempty
  have hk := cut_in_image h hd he
  exact opposite_rooms hs ht (boundary_forward hu hs hm hg.1) (cut_reverse hk)
    (hm ha) hc (sector_forward h.pair hd he (hi ha)) (opposite_critical_value h hd he)

theorem transport_ordinary (hu : Room c U) (hv : Room c V) (hs : Room c S) (ht : Room c T)
    (hm : MapsTo (quadraticMap c) U S) (hl : MapsTo (quadraticMap c) V T)
    (hx : Faces c g U V x) (ho : (0:ℂ) ∈ U ∨ ∃ y, Gate c g U 0 y ∧ x ≠ y) :
    Faces c g S T (quadraticMap c x) := by
  obtain ⟨hf,u,v,h,hi,hj⟩ := hx
  have ha : (0:ℂ) ∉ raySector g x u v ∧ ∃ a ∈ U, -a ∈ raySector g x v u := by
    rcases ho with hz | ⟨y,hy,hn⟩
    · exact inside_source h hi hz
    · exact outside_source hu h hf hi hy hn
  obtain ⟨hz,a,ha,ha'⟩ := ha
  obtain ⟨b,hb⟩ := hv.connected.nonempty
  obtain ⟨d,hd,he⟩ := narrow_side h hz
  exact opposite_rooms hs ht (boundary_forward hu hs hm hf) (cut_in_image h hd he)
    (hm ha) (hl hb) (image_from_reverse h hd he (hi ha) ha')
    (sector_forward h.pair hd he (hj hb))

end LeanLibrary.TransportProjection
