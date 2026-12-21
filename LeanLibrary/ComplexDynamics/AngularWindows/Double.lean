module

public import LeanLibrary.ComplexDynamics.AngularWindows.Defs

public section

namespace LeanLibrary.AngularWindows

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

theorem window_forward {g : ℂ → ℂ} {c : ℂ} {a b : ℝ}
    (he : ∀ t r : ℝ, 0 < r → quadraticMap c (dynRay g (direction t) r) =
      dynRay g (direction (2*t)) (2*r)) :
    MapsTo (quadraticMap c) (angularWindow g a b) (angularWindow g (2*a) (2*b)) := by
  -- BEGIN PROOF
  rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
  change 0 < r at hr
  have ht' : 2 * t ∈ Ioo (2 * a) (2 * b) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr' : 0 < 2 * r := by linarith
  exact ⟨(2 * t, 2 * r), ⟨ht', hr'⟩, (he t r hr).symm⟩
  -- END PROOF

end LeanLibrary.AngularWindows
