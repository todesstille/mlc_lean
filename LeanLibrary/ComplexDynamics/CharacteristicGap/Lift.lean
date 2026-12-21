module

public import LeanLibrary.ComplexDynamics.CharacteristicGap.Defs

public section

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

theorem half_gap_cases {A B a b : ℝ} (ha : direction (2*A) = direction a)
    (hb : direction (2*B) = direction b) :
    direction (A+(b-a)/2) = direction B ∨
    direction (B+(1-(b-a))/2) = direction A := by
  -- BEGIN PROOF
  obtain ⟨k, hk⟩ := equal_phase_period ha
  obtain ⟨l, hl⟩ := equal_phase_period hb
  let n : ℤ := (k - l) / 2
  have hn : k - l = 2 * n ∨ k - l = 2 * n + 1 := by dsimp [n]; omega
  rcases hn with hn | hn
  · have hn' : (k : ℝ) - l = 2 * (n : ℝ) := by exact_mod_cast hn
    left
    rw [show A + (b - a) / 2 = B + (n : ℝ) by linarith [hk, hl, hn']]
    exact direction_periodic B n
  · have hn' : (k : ℝ) - l = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
    right
    rw [show B + (1 - (b - a)) / 2 = A + ((-n : ℤ) : ℝ) by push_cast; linarith [hk, hl, hn']]
    exact direction_periodic A (-n)
  -- END PROOF

end LeanLibrary.CharacteristicGap
