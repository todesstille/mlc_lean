module

public import LeanLibrary.ComplexDynamics.SectorFrontier.Defs

public section

namespace LeanLibrary.SectorFrontier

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
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents

theorem trace_pair {g : ℂ → ℂ} {c x u v : ℂ} (h : LandingPair c g x u v) :
    (offPair g u v x)ᶜ = insert x ((dynRay g u '' Ioi 0) ∪ (dynRay g v '' Ioi 0)) := by
  -- BEGIN PROOF
  ext y
  constructor
  · intro hy
    apply mem_insert_iff.mpr
    by_cases hu : y ∈ offRay g u x
    · have hv : y ∉ offRay g v x := fun hv => hy ⟨hu, hv⟩
      rcases ray_trace h.right hv with he | ⟨t, ht, he⟩
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨t, ht, he.symm⟩)
    · rcases ray_trace h.left hu with he | ⟨t, ht, he⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨t, ht, he.symm⟩)
  · intro hy hp
    rcases mem_insert_iff.mp hy with hyEq | hyRays
    · subst y
      exact (off_endpoint h.left hp.1 x).1 rfl
    · rcases hyRays with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact on_boundary_ray h.left ht hp.1
      · exact on_boundary_ray h.right ht hp.2
  -- END PROOF

end LeanLibrary.SectorFrontier
