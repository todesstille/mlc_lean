module

public import LeanLibrary.ComplexDynamics.CentralWindows.Defs

public section

namespace LeanLibrary.CentralWindows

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

theorem half_window {g : ℂ → ℂ} (a b : ℝ)
    (he : ∀ t r : ℝ, 0 < r → dynRay g (direction (t+1/2)) r = -dynRay g (direction t) r) :
    angularWindow g (a+1/2) (b+1/2) = Neg.neg '' angularWindow g a b := by
  -- BEGIN PROOF
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨t, r⟩, ht, rfl⟩
    have ht' : (a + 1 / 2 < t ∧ t < b + 1 / 2) ∧ 0 < r := ht
    have hs : (t - 1 / 2, r) ∈ openStrip a b :=
      ⟨⟨by linarith [ht'.1.1], by linarith [ht'.1.2]⟩, ht'.2⟩
    refine ⟨angularChart g (t - 1 / 2, r), ⟨(t - 1 / 2, r), hs, rfl⟩, ?_⟩
    have he' := he (t - 1 / 2) r ht'.2
    rw [sub_add_cancel] at he'
    exact he'.symm
  · rintro z ⟨_, ⟨⟨t, r⟩, ht, rfl⟩, rfl⟩
    have ht' : (a < t ∧ t < b) ∧ 0 < r := ht
    exact ⟨(t + 1 / 2, r), ⟨⟨by linarith [ht'.1.1], by linarith [ht'.1.2]⟩, ht'.2⟩,
      he t r ht'.2⟩
  -- END PROOF

end LeanLibrary.CentralWindows
