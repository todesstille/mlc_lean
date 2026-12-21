module

public import LeanLibrary.ComplexDynamics.WindowPullback.Defs

public section

namespace LeanLibrary.WindowPullback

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

theorem window_surjective {g : ℂ → ℂ} {c : ℂ} (h : ExteriorChart c g) (a b : ℝ) :
    SurjOn (quadraticMap c) (angularWindow g a b) (angularWindow g (2*a) (2*b)) := by
  -- BEGIN PROOF
  rintro z ⟨⟨t, r⟩, ht, rfl⟩
  have ht' : ((2 * a < t ∧ t < 2 * b) ∧ 0 < r) := ht
  obtain ⟨⟨ha, hb⟩, hr⟩ := ht'
  have hr' : 0 < r / 2 := by linarith
  have hm : (t / 2, r / 2) ∈ openStrip a b :=
    ⟨⟨by linarith, by linarith⟩, hr'⟩
  refine ⟨angularChart g (t / 2, r / 2), ⟨(t / 2, r / 2), hm, rfl⟩, ?_⟩
  change quadraticMap c (dynRay g (direction (t / 2)) (r / 2)) =
    dynRay g (direction t) r
  rw [double_chart h hr', show 2 * (t / 2) = t by ring, show 2 * (r / 2) = r by ring]
  -- END PROOF

end LeanLibrary.WindowPullback
