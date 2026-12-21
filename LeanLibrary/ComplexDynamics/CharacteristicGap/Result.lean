module

public import LeanLibrary.ComplexDynamics.CharacteristicGap.Double
public import LeanLibrary.ComplexDynamics.CharacteristicGap.Square
public import LeanLibrary.ComplexDynamics.CharacteristicGap.Lift
public import LeanLibrary.ComplexDynamics.CharacteristicGap.Half
public import LeanLibrary.ComplexDynamics.CharacteristicGap.Wide
public import LeanLibrary.ComplexDynamics.CharacteristicGap.Forbidden
public import LeanLibrary.ComplexDynamics.CharacteristicGap.Angle

public section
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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}

theorem last_doubling (h : CharacteristicGap c g x a b m) :
    direction (2*angleAfter m a) = direction a ∧
    direction (2*angleAfter m b) = direction b := by
  rw [← angle_next,← angle_next]
  exact ⟨h.leftReturn,h.rightReturn⟩

theorem last_gap (h : CharacteristicGap c g x a b m) :
    angularWidth (direction (angleAfter m b)) (direction (angleAfter m a))
      (previousWidth a b) ∧ previousWidth a b < 1/2 := by
  obtain ⟨hl,hr⟩ := last_doubling h
  have he := (half_gap_cases hl hr).resolve_left (fun hs =>
    exclude_short h.lower h.minimal (short_previous h.lower h.upper hs))
  exact ⟨long_previous h.lower h.upper he,by unfold previousWidth; linarith [h.lower]⟩

end LeanLibrary.CharacteristicGap
