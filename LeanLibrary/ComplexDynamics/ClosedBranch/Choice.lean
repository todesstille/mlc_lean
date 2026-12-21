module

public import LeanLibrary.ComplexDynamics.ClosedBranch.Defs

public section

namespace LeanLibrary.ClosedBranch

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

theorem branch_choice {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m i : ℕ}
    (h : CharacteristicGap c g x a b m)
    (hi : stageWindows g a b m i ⊆ (quadraticMap c) ⁻¹' oppositeSector g x a b)
    (ha : RegularOnClosure (quadraticMap c) (upperSheet g c x a b m))
    (hb : RegularOnClosure (quadraticMap c) (lowerSheet g c x a b m)) :
    ∃ T : Set ℂ, ConformalStep c T (oppositeSector g x a b) ∧
      stageWindows g a b m i ⊆ T ∧ RegularOnClosure (quadraticMap c) T := by
  -- BEGIN PROOF
  obtain ⟨hl, hr, he, hd⟩ := cut_sheets h
  rw [he] at hi
  have hp := orbit_pair h i
  rcases simultaneous_choice hp.left hp.right (stage_scale h.lower m i).1
      hl.source hr.source hd hi with hu | hu
  · exact ⟨_, hl, hu, ha⟩
  · exact ⟨_, hr, hu, hb⟩
  -- END PROOF

end LeanLibrary.ClosedBranch
