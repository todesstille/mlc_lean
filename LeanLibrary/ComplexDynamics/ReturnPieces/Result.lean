module

public import LeanLibrary.ComplexDynamics.ReturnPieces.Scale
public import LeanLibrary.ComplexDynamics.ReturnPieces.Last
public import LeanLibrary.ComplexDynamics.ReturnPieces.Initial
public import LeanLibrary.ComplexDynamics.ReturnPieces.Left
public import LeanLibrary.ComplexDynamics.ReturnPieces.Degree
public import LeanLibrary.ComplexDynamics.ReturnPieces.Forward

public section
noncomputable section

namespace LeanLibrary.ReturnPieces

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m i : ℕ} {D : Set ℂ}

theorem piece_disjoint (h : CharacteristicGap c g x a b m) (k : ReturnPiece c g x a b m i D) :
    Disjoint D (frontier (characteristicSector g x a b)) :=
  return_disjoint (stage_degree h k).maps (boundary_avoids h (by omega))

theorem intermediate_side (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m i D) (hl : 0 < i) (hu : i ≤ m) :
    D ⊆ oppositeSector g x a b :=
  window_outside h.landing h.lower h.upper (stage_scale h.lower m i).1
    (stage_degree h k).connected.isPreconnected (piece_disjoint h k) (left_window k)
    (h.first i hl hu) (orbit_avoids h (by omega : i ≤ m+1) zero_lt_one).1

theorem initial_side (h : CharacteristicGap c g x a b m)
    (k : ReturnPiece c g x a b m 0 D) : D ⊆ characteristicSector g x a b := by
  have he := left_window k
  rw [show angleAfter 0 a = a by simp [angleAfter]] at he
  exact window_returns h.landing h.lower h.upper (stage_scale h.lower m 0).1
    (stage_degree h k).connected.isPreconnected (piece_disjoint h k) he

end LeanLibrary.ReturnPieces
