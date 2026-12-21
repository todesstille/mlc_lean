module

public import LeanLibrary.ComplexDynamics.CutNesting.Closed
public import LeanLibrary.ComplexDynamics.CutNesting.Line
public import LeanLibrary.ComplexDynamics.CutNesting.Boundary
public import LeanLibrary.ComplexDynamics.CutNesting.Disjoint
public import LeanLibrary.ComplexDynamics.CutNesting.Limit
public import LeanLibrary.ComplexDynamics.CutNesting.Bounded

public section
noncomputable section

namespace LeanLibrary.CutNesting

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

variable {g : ℂ → ℂ} {c x u v y r s : ℂ} {U : Set ℂ}

theorem nested_sides (h : Cut c g x u v) (k : Cut c g y r s)
    (hn : x ≠ y) (hx : x ∈ raySector g y s r) (hy : y ∈ raySector g x u v) :
    closure (raySector g y r s) ⊆ raySector g x u v := by
  obtain ⟨hc,hm,_,he⟩ := cut_geometry k
  obtain ⟨d,hd⟩ := cut_width h
  have ha := line_in_side (cut_reverse k) h hn.symm hx (whole_line h)
  exact sector_containment h.pair hd hc.isPreconnected (line_avoids ha he) ⟨y,hm,hy⟩

theorem facing_sides (h : Cut c g x u v) (k : Cut c g y r s)
    (hn : x ≠ y) (hx : x ∈ raySector g y s r) (hy : y ∈ raySector g x v u) :
    Disjoint (closure (raySector g x u v)) (closure (raySector g y r s)) := by
  have hi := nested_sides (cut_reverse h) k hn hx hy
  rw [(cut_geometry h).2.2.2]
  exact Set.disjoint_left.mpr fun _ ha hb => ha (hi hb)

theorem gate_unique (hr : Room c U) {b : ℂ} (hx : Gate c g U b x)
    (hy : Gate c g U b y) : x = y := by
  by_contra hn
  change x ≠ y at hn
  obtain ⟨hx',i,j,h,hi,hb⟩ := hx
  obtain ⟨hy',l,m,k,hl,hb'⟩ := hy
  have ax := frontier_subset_closure hx'
  have ay := frontier_subset_closure hy'
  have hf := (room_boundary_filled hr).1
  have hd := facing_sides h k hn (side_from_closure (cut_reverse k) ax (hf ax) hn hl)
    (side_from_closure (cut_reverse h) ay (hf ay) hn.symm hi)
  exact Set.disjoint_left.mp hd (subset_closure hb) (subset_closure hb')

end LeanLibrary.CutNesting
