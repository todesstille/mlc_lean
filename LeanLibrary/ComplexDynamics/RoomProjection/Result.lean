module

public import LeanLibrary.ComplexDynamics.RoomProjection.Outside
public import LeanLibrary.ComplexDynamics.RoomProjection.Lift
public import LeanLibrary.ComplexDynamics.RoomProjection.Point
public import LeanLibrary.ComplexDynamics.RoomProjection.Common
public import LeanLibrary.ComplexDynamics.RoomProjection.Other

public section
noncomputable section

namespace LeanLibrary.RoomProjection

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

variable {g : ℂ → ℂ} {c x y z w : ℂ} {U V W : Set ℂ}

theorem projection_exists (h : RayModel c g) (hu : Room c U) (hv : Room c V)
    (hd : Disjoint U V) : ∃ x, Faces c g U V x := by
  obtain ⟨b,hb⟩ := hv.connected.nonempty
  obtain ⟨a,ha⟩ := gate_exists h hu (hv.inside hb) (outside_room hu hv hd b hb)
  exact ⟨a,gate_to_faces hu hv ha hb⟩

theorem projection_unique (hu : Room c U) (hv : Room c V) (hx : Faces c g U V x)
    (hy : Faces c g U V y) : x = y := by
  obtain ⟨b,hb⟩ := hv.connected.nonempty
  exact gate_unique hu (faces_to_gate hx hb) (faces_to_gate hy hb)

theorem projection_tree (hu : Room c U) (hv : Room c V) (hw : Room c W)
    (hx : Faces c g U V x) (hy : Faces c g U W y) (hn : x ≠ y)
    (hz : Faces c g V U z) (ht : Faces c g V W w) : z = w := by
  obtain ⟨ha,u,v,h,hi,hj⟩ := hx
  have hk := other_side hu h ha hi hy hn
  by_cases he : z = x
  · by_cases hf : w = x
    · exact he.trans hf.symm
    · exact projection_unique hv hu hz (common_projection h hv hw.connected.nonempty hj hk hi ht hf)
  · exact projection_unique hv hw (common_projection h hv hu.connected.nonempty hj hi hk hz he) ht

end LeanLibrary.RoomProjection
