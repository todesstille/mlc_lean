module

public import LeanLibrary.ComplexDynamics.WindowSide.Defs

public section

namespace LeanLibrary.WindowSide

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

theorem wrap_meets {g : ℂ → ℂ} {c x : ℂ} {a b A w : ℝ}
    (h : LandingPair c g x (direction a) (direction b)) (ha : a < b) (hb : b < a+1)
    (hw : 0 < w) (he : direction A = direction b) :
    (angularWindow g A (A+w) ∩ raySector g x (direction b) (direction a)).Nonempty := by
  -- BEGIN PROOF
  rw [(window_shift_eq (equal_phase_period he) window_period).1]
  have hmin : b < min (b+w) (a+1) := lt_min (by linarith) hb
  obtain ⟨t, hbt, ht⟩ := exists_between hmin
  have hr : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨dynRay g (direction t) 1, ?_, beyond_rays h ha hbt (ht.trans_le (min_le_right _ _)) hr⟩
  exact ⟨(t, 1), ⟨⟨hbt, ht.trans_le (min_le_left _ _)⟩, hr⟩, rfl⟩
  -- END PROOF

end LeanLibrary.WindowSide
