module

public import LeanLibrary.ComplexDynamics.EdgeFibers.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FourRayReturn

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

def fourRayBoundary (g : ℂ → ℂ) (x y : ℂ) (a b : ℝ) (m : ℕ) :=
  {x,y} ∪ ((openRay g a ∪ openRay g (rightInner a b m)) ∪
    (openRay g b ∪ openRay g (leftInner a b m)))

structure FourRayReturn (c : ℂ) (g : ℂ → ℂ) (x : ℂ) (a b : ℝ) (m : ℕ)
    (U : Set ℂ) (y : ℂ) : Prop where
  subset : U ⊆ characteristicSector g x a b
  degree : DegreeTwoOn ((quadraticMap c)^[m+1]) U (characteristicSector g x a b) c
  second : y ∈ characteristicSector g x a b
  distinct : y ≠ x
  preimage : (quadraticMap c)^[m+1] y = x
  left : RayEnd c g (direction (leftInner a b m)) y
  right : RayEnd c g (direction (rightInner a b m)) y
  boundary : frontier U = fourRayBoundary g x y a b m
  regular : ∀ z ∈ frontier U, deriv ((quadraticMap c)^[m+1]) z ≠ 0
  windows : U ∩ outside c = twoWindows g a b ((b-a)/(2:ℝ)^(m+1))

end LeanLibrary.FourRayReturn
