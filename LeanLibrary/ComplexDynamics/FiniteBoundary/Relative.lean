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

theorem boundary_difference {B U K : Set ℂ} {x y : ℂ}
    (ho : IsOpen B) (hi : B ⊆ K) (hk : IsClosed K)
    (hb : frontier B ⊆ closure U) (hf : frontier U ∩ K = {x,y}) :
    frontier (B ∩ (closure U)ᶜ) ⊆ {x,y} := by
  -- BEGIN PROOF
  intro z hz
  have hcl := frontier_subset_closure hz
  have hzB : z ∈ closure B := closure_mono inter_subset_left hcl
  have hzK := closure_minimal hi hk hzB
  have hopen : IsOpen (B ∩ (closure U)ᶜ) := ho.inter isClosed_closure.isOpen_compl
  rw [hopen.frontier_eq] at hz
  have hzU : z ∈ closure U := by
    by_contra hn
    have hznotB : z ∉ B := fun hmem => hz.2 ⟨hmem, hn⟩
    apply hn
    apply hb
    rw [ho.frontier_eq]
    exact ⟨hzB, hznotB⟩
  have hzi : z ∈ closure (closure U)ᶜ := closure_mono inter_subset_right hcl
  rw [closure_compl] at hzi
  rw [← hf]
  exact ⟨⟨hzU, fun hmem => hzi (interior_mono subset_closure hmem)⟩, hzK⟩
  -- END PROOF

end LeanLibrary.FiniteBoundary
