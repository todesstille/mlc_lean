module

public import LeanLibrary.ComplexDynamics.SectorProbe.Defs

public section

namespace LeanLibrary.SectorProbe

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization

theorem ray_union_connected {g : ℂ → ℂ} {c y w : ℂ} (h : RayEnd c g w y) :
    IsPreconnected (insert y (dynRay g w '' Ioi 0)) := by
  -- BEGIN PROOF
  have hc := isPreconnected_Ioi.image (dynRay g w) (ray_data h.chart.toExternalSeries h.unit).1
  have hl : y ∈ closure (dynRay g w '' Ioi 0) :=
    mem_closure_of_tendsto h.landing
      (eventually_mem_nhdsWithin.mono fun t ht => mem_image_of_mem (dynRay g w) ht)
  exact hc.subset_closure (subset_insert _ _) (insert_subset_iff.mpr ⟨hl, subset_closure⟩)
  -- END PROOF

end LeanLibrary.SectorProbe
