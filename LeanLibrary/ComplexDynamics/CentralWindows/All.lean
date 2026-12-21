module

public import LeanLibrary.ComplexDynamics.CentralWindows.Defs

public section

namespace LeanLibrary.CentralWindows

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
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree
open LeanLibrary.ProperComponent
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback

theorem both_preimages {c : ℂ} {E S : Set ℂ} (he : E ⊆ outside c)
    (hi : quadraticMap c '' E = S ∩ outside c) :
    ((quadraticMap c) ⁻¹' S) ∩ outside c = E ∪ Neg.neg '' E := by
  -- BEGIN PROOF
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzout⟩
    have hm : quadraticMap c z ∈ S ∩ outside c :=
      ⟨hz, (outside_invariant c z).mpr hzout⟩
    rw [← hi] at hm
    obtain ⟨y, hy, hyz⟩ := hm
    rcases (quadratic_fiber c z y).mp hyz.symm with rfl | hzy
    · exact Or.inl hy
    · exact Or.inr ⟨y, hy, hzy.symm⟩
  · have hm : MapsTo (quadraticMap c) E S := by
      intro y hy
      have hy' := mem_image_of_mem (quadraticMap c) hy
      rw [hi] at hy'
      exact hy'.1
    rintro z (hz | ⟨y, hy, rfl⟩)
    · exact ⟨hm hz, he hz⟩
    · have hq : quadraticMap c (-y) = quadraticMap c y :=
        (quadratic_fiber c (-y) y).mpr (Or.inr rfl)
      have hs : quadraticMap c (-y) ∈ S := hq.symm ▸ hm hy
      have ht : quadraticMap c (-y) ∈ outside c :=
        hq.symm ▸ (outside_invariant c y).mpr (he hy)
      exact ⟨hs, (outside_invariant c (-y)).mp ht⟩
  -- END PROOF

end LeanLibrary.CentralWindows
