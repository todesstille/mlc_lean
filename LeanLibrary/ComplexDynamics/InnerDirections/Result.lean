module

public import LeanLibrary.ComplexDynamics.InnerDirections.Scale
public import LeanLibrary.ComplexDynamics.InnerDirections.Opposite
public import LeanLibrary.ComplexDynamics.InnerDirections.Switch
public import LeanLibrary.ComplexDynamics.InnerDirections.Repeat
public import LeanLibrary.ComplexDynamics.InnerDirections.Land

public section
noncomputable section

namespace LeanLibrary.InnerDirections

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}

theorem penultimate_rays (h : CharacteristicGap c g x a b m) :
    direction (angleAfter m (leftInner a b m)) = -direction (angleAfter m b) ∧
    direction (angleAfter m (rightInner a b m)) = -direction (angleAfter m a) := by
  obtain ⟨hl,hr⟩ := inner_scale a b m
  rw [hl,hr]
  exact opposite_directions (last_gap h).1 (last_scale a b m).2

theorem inner_return (h : CharacteristicGap c g x a b m) :
    direction (angleAfter (m+1) (leftInner a b m)) = direction b ∧
    direction (angleAfter (m+1) (rightInner a b m)) = direction a :=
  ⟨inner_switch (penultimate_rays h).1 (last_doubling h).2,
    inner_switch (penultimate_rays h).2 (last_doubling h).1⟩

theorem inner_landings (h : CharacteristicGap c g x a b m) :
    (∃ z, RayEnd c g (direction (leftInner a b m)) z) ∧
    (∃ z, RayEnd c g (direction (rightInner a b m)) z) := by
  have hc := h.landing.left.chart
  obtain ⟨hl,hr⟩ := inner_return h
  have ha := h.leftReturn
  have hb := h.rightReturn
  rw [angle_power] at hl hr ha hb
  exact ⟨preperiodic_landing hc (Nat.succ_pos m) (square_repeat hl hb),
    preperiodic_landing hc (Nat.succ_pos m) (square_repeat hr ha)⟩

end LeanLibrary.InnerDirections
