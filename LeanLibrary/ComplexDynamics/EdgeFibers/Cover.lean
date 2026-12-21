module

public import LeanLibrary.ComplexDynamics.EdgeFibers.Defs

public section

namespace LeanLibrary.EdgeFibers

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
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary

theorem ray_fiber {U A B R : Set ℂ} {m : ℕ} {c : ℂ}
    (hr : RegularOnClosure ((quadraticMap c)^[m]) U)
    (ha : A ⊆ closure U) (hb : B ⊆ closure U) (hd : Disjoint A B)
    (he : (quadraticMap c)^[m+1] '' A = R) (hf : (quadraticMap c)^[m+1] '' B = R) :
    pullDomain ((quadraticMap c)^[m+1]) (closure U) R = A ∪ B := by
  -- BEGIN PROOF
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzR⟩
    have hzA : (quadraticMap c)^[m + 1] z ∈ (quadraticMap c)^[m + 1] '' A := by
      rwa [he]
    have hzB : (quadraticMap c)^[m + 1] z ∈ (quadraticMap c)^[m + 1] '' B := by
      rwa [hf]
    obtain ⟨y, hy, hyz⟩ := hzA
    obtain ⟨w, hw, hwz⟩ := hzB
    have hn : y ≠ w := fun h => Set.disjoint_left.mp hd hy (h.symm ▸ hw)
    rcases two_fiber_max hr (ha hy) (hb hw) hz hn (hyz.trans hwz.symm) hyz.symm with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hw
  · intro z hz
    rcases hz with hzA | hzB
    · exact ⟨ha hzA, he ▸ mem_image_of_mem _ hzA⟩
    · exact ⟨hb hzB, hf ▸ mem_image_of_mem _ hzB⟩
  -- END PROOF

end LeanLibrary.EdgeFibers
