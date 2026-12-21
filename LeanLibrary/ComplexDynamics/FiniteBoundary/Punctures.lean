module

public import LeanLibrary.ComplexDynamics.FiniteBoundary.Defs

public section

namespace LeanLibrary.FiniteBoundary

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
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing
open LeanLibrary.PrimaryFourRays
open LeanLibrary.TrappedReturn
open LeanLibrary.ClosedReturnMap
open LeanLibrary.ClosedPullback
open LeanLibrary.ExternalPotential
open LeanLibrary.ConnectedSublevel
open LeanLibrary.SectorTruncation
open LeanLibrary.DecreasingContinua
open LeanLibrary.ReturnHeights
open LeanLibrary.ReturnIntersection

theorem finite_boundary_empty {B : Set ℂ} {x y : ℂ} (ho : IsOpen B)
    (hh : frontier B ⊆ {x,y}) (he : ∃ w ∉ B, w ∉ ({x,y} : Set ℂ))
    (hs : IsPreconnected ({x,y}ᶜ : Set ℂ)) (hi : Disjoint B {x,y}) : B = ∅ := by
  -- BEGIN PROOF
  have hcover : ({x,y}ᶜ : Set ℂ) ⊆ B ∪ (closure B)ᶜ := by
    intro z hz
    by_cases hB : z ∈ B
    · exact Or.inl hB
    · refine Or.inr fun hc => hz (hh ?_)
      rw [frontier, ho.interior_eq]
      exact ⟨hc, hB⟩
  have hd : Disjoint B (closure B)ᶜ := disjoint_compl_right_iff_subset.mpr subset_closure
  obtain ⟨w, hw, hxy⟩ := he
  have hsub := (one_sheet ho isClosed_closure.isOpen_compl hd hs hcover).resolve_left
    (fun h => hw (h hxy))
  apply subset_empty_iff.mp
  intro z hz
  have hz' : z ∈ ({x,y}ᶜ : Set ℂ) := fun hmem => Set.disjoint_left.mp hi hz hmem
  exact (hsub hz' (subset_closure hz)).elim
  -- END PROOF

end LeanLibrary.FiniteBoundary
