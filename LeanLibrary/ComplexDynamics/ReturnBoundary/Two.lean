module

public import LeanLibrary.ComplexDynamics.ReturnBoundary.Defs

public section

namespace LeanLibrary.ReturnBoundary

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

theorem two_fiber_max {U : Set ℂ} {m : ℕ} {c z y w : ℂ}
    (hr : RegularOnClosure ((quadraticMap c)^[m]) U)
    (hz : z ∈ closure U) (hy : y ∈ closure U) (hw : w ∈ closure U)
    (hn : z ≠ y) (he : (quadraticMap c)^[m+1] z = (quadraticMap c)^[m+1] y)
    (hf : (quadraticMap c)^[m+1] w = (quadraticMap c)^[m+1] z) :
    w = z ∨ w = y := by
  -- BEGIN PROOF
  simp only [Function.iterate_succ_apply'] at he hf
  have hyneg : (quadraticMap c)^[m] y = -(quadraticMap c)^[m] z := by
    rcases (quadratic_fiber c _ _).mp he.symm with heq | hneg
    · exact (hn (hr.injective hy hz heq).symm).elim
    · exact hneg
  rcases (quadratic_fiber c _ _).mp hf with heq | hneg
  · exact Or.inl (hr.injective hw hz heq)
  · exact Or.inr (hr.injective hw hy (hneg.trans hyneg.symm))
  -- END PROOF

end LeanLibrary.ReturnBoundary
