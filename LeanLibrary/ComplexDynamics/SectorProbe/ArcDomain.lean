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

theorem ray_union_off {g : ℂ → ℂ} {c u v x y w : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v x)
    (l : RayEnd c g w y) (hn : x ≠ y)
    (ha : ∀ t : ℝ, 0 < t → dynRay g w t ∈ offPair g u v x) :
    insert y (dynRay g w '' Ioi 0) ⊆ offPair g u v x := by
  -- BEGIN PROOF
  refine insert_subset_iff.mpr ⟨filled_off_pair h k (end_inside l) hn.symm, ?_⟩
  rintro z ⟨t, ht, rfl⟩
  exact ha t ht
  -- END PROOF

end LeanLibrary.SectorProbe
