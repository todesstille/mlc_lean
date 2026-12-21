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

theorem whole_line {g : ℂ → ℂ} {c x u v : ℂ} (h : Cut c g x u v) :
    IsPreconnected (offPair g u v x)ᶜ ∧ x ∈ (offPair g u v x)ᶜ := by
  -- BEGIN PROOF
  have arc {w : ℂ} (hw : RayEnd c g w x) :
      IsPreconnected (insert x (dynRay g w '' Ioi 0)) := by
    have hc := isPreconnected_Ioi.image (dynRay g w)
      (ray_data hw.chart.toExternalSeries hw.unit).1
    have hl : x ∈ closure (dynRay g w '' Ioi 0) :=
      mem_closure_of_tendsto hw.landing
        (eventually_mem_nhdsWithin.mono fun t ht => mem_image_of_mem (dynRay g w) ht)
    exact hc.subset_closure (subset_insert _ _) (insert_subset_iff.mpr ⟨hl, subset_closure⟩)
  rw [trace_pair h.pair]
  refine ⟨?_, mem_insert _ _⟩
  rw [Set.insert_union_distrib]
  exact IsPreconnected.union x (mem_insert _ _) (mem_insert _ _)
    (arc h.pair.left) (arc h.pair.right)
  -- END PROOF

end LeanLibrary.CutNesting
