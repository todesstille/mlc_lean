module

public import LeanLibrary.ComplexDynamics.WindowSide.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CharacteristicGap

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

def angleAfter (i : ℕ) (a : ℝ) := (2:ℝ)^i * a

structure CharacteristicGap (c : ℂ) (g : ℂ → ℂ) (x : ℂ) (a b : ℝ) (m : ℕ) : Prop where
  landing : LandingPair c g x (direction a) (direction b)
  lower : a < b
  upper : b < a+1
  leftReturn : direction (angleAfter (m+1) a) = direction a
  rightReturn : direction (angleAfter (m+1) b) = direction b
  first : ∀ i, 0 < i → i ≤ m → direction (angleAfter i a) ≠ direction a
  gap : ∀ i ≤ m, ∀ t ∈ Ioo a b,
    direction t ≠ direction (angleAfter i a) ∧ direction t ≠ direction (angleAfter i b)
  minimal : ∀ d, angularWidth (direction (angleAfter m a)) (direction (angleAfter m b)) d →
    b-a ≤ d

def characteristicSector (g : ℂ → ℂ) (x : ℂ) (a b : ℝ) :=
  raySector g x (direction a) (direction b)

def oppositeSector (g : ℂ → ℂ) (x : ℂ) (a b : ℝ) :=
  raySector g x (direction b) (direction a)

def previousWidth (a b : ℝ) := (1-(b-a))/2

end LeanLibrary.CharacteristicGap
