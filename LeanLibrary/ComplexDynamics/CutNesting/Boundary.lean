module

public import LeanLibrary.ComplexDynamics.CutNesting.Defs

public section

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

theorem line_in_side {g : ℂ → ℂ} {c x u v y r s : ℂ}
    (h : Cut c g x u v) (k : Cut c g y r s) (hn : x ≠ y)
    (hy : y ∈ raySector g x u v)
    (hl : IsPreconnected (offPair g r s y)ᶜ ∧ y ∈ (offPair g r s y)ᶜ) :
    (offPair g r s y)ᶜ ⊆ raySector g x u v := by
  -- BEGIN PROOF
  obtain ⟨d, hd⟩ := cut_width h
  refine sector_containment h.pair hd hl.1 ?_ ⟨y, hl.2, hy⟩
  intro z hz
  by_contra hn'
  exact Set.disjoint_left.mp (separated_boundaries h.pair k.pair hn) hn' hz
  -- END PROOF

end LeanLibrary.CutNesting
