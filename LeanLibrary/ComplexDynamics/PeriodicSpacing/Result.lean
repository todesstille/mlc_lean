module

public import LeanLibrary.ComplexDynamics.PeriodicSpacing.Power
public import LeanLibrary.ComplexDynamics.PeriodicSpacing.Integer
public import LeanLibrary.ComplexDynamics.PeriodicSpacing.Spacing
public import LeanLibrary.ComplexDynamics.PeriodicSpacing.Gap
public import LeanLibrary.ComplexDynamics.PeriodicSpacing.Step
public import LeanLibrary.ComplexDynamics.PeriodicSpacing.First

public section
noncomputable section

namespace LeanLibrary.PeriodicSpacing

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

variable {g : ℂ → ℂ} {c x u v : ℂ} {p m : ℕ} {a b d : ℝ}

theorem periodic_spacing (hp : 0 < p) (hu : periodicDirection p u)
    (hv : periodicDirection p v) (hd : angularWidth u v d) :
    firstAngle p ≤ d :=
  integer_spacing hp hd.1 (period_integer (width_power hu hv hd))

theorem grid_gap (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hb : b < a+1) (hw : b-a = firstAngle (m+1))
    (hu : exactDirection (m+1) (direction a)) (hv : periodicDirection (m+1) (direction b)) :
    CharacteristicGap c g x a b m := by
  have hp := Nat.succ_pos m
  refine ⟨h,ha,hb,(angle_power _ _).trans hu.1.2,(angle_power _ _).trans hv.2,
    period_first hu,?_,?_⟩
  · intro i _ t ht
    have hn : ¬periodicDirection (m+1) (direction t) :=
      fun he => neighbor_gap hw hb ht hu.1 he (fun _ _ _ => periodic_spacing hp)
    exact ⟨fun he => hn (he.symm ▸ periodic_angle_image hu.1 i),
      fun he => hn (he.symm ▸ periodic_angle_image hv i)⟩
  · intro d hd
    rw [hw]
    exact periodic_spacing hp (periodic_angle_image hu.1 m) (periodic_angle_image hv m) hd

end LeanLibrary.PeriodicSpacing
