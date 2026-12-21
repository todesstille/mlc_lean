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

theorem window_period {g : ℂ → ℂ} (a b : ℝ) (n : ℤ) :
    angularWindow g (a+n) (b+n) = angularWindow g a b := by
  -- BEGIN PROOF
  apply Subset.antisymm
  · rintro z ⟨⟨t, r⟩, ⟨⟨hlt, hgt⟩, hr⟩, rfl⟩
    change a + (n : ℝ) < t at hlt
    change t < b + (n : ℝ) at hgt
    have hmem : (t - (n : ℝ), r) ∈ openStrip a b :=
      ⟨⟨(lt_sub_iff_add_lt).2 hlt,
        (sub_lt_iff_lt_add).2 hgt⟩, hr⟩
    refine ⟨(t - (n : ℝ), r), hmem, ?_⟩
    simp only [angularChart, sub_eq_add_neg, ← Int.cast_neg, direction_periodic]
  · rintro z ⟨⟨t, r⟩, ⟨⟨hlt, hgt⟩, hr⟩, rfl⟩
    refine ⟨(t + (n : ℝ), r), ⟨⟨add_lt_add_left hlt (n : ℝ), add_lt_add_left hgt (n : ℝ)⟩, hr⟩, ?_⟩
    simp only [angularChart, direction_periodic]
  -- END PROOF

end LeanLibrary.WindowPullback
