module

public import LeanLibrary.ComplexDynamics.RoomProjection.Defs

public section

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

theorem common_projection {g : ℂ → ℂ} {c x u v z : ℂ} {U V W : Set ℂ}
    (h : Cut c g x u v) (hv : Room c V) (hu : U.Nonempty)
    (hi : V ⊆ raySector g x u v) (ho : U ⊆ raySector g x v u)
    (hw : W ⊆ raySector g x v u) (hf : Faces c g V U z) (hn : z ≠ x) :
    Faces c g V W z := by
  -- BEGIN PROOF
  obtain ⟨hz, r, s, hk, hV, hU⟩ := hf
  have hc := frontier_subset_closure hz
  have hz' := side_from_closure h hc ((room_boundary_filled hv).1 hc) hn hi
  have hl := line_in_side h hk hn.symm hz' (whole_line hk)
  obtain ⟨hconn, _, _, hEq⟩ := cut_geometry (cut_reverse h)
  obtain ⟨d, hd⟩ := cut_width hk
  obtain ⟨a, ha⟩ := hu
  have hsub := sector_containment hk.pair hd hconn.isPreconnected (line_avoids hl hEq)
    ⟨a, subset_closure (ho ha), hU ha⟩
  exact ⟨hz, r, s, hk, hV, hw.trans (subset_closure.trans hsub)⟩
  -- END PROOF

end LeanLibrary.RoomProjection
