module

public import LeanLibrary.ComplexDynamics.CharacteristicBoundary.Defs

public section

namespace LeanLibrary.CharacteristicBoundary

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

theorem missing_direction {g : ℂ → ℂ} {c x u : ℂ} {a b r : ℝ} (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hb : b < a+1) (hu : ‖u‖ = 1) (hr : 0 < r)
    (hn : ∀ t ∈ Ioo a b, direction t ≠ u)
    (he : ∀ t s : ℝ, 0 < s → dynRay g (direction t) s = dynRay g u r → direction t = u) :
    dynRay g u r ∉ characteristicSector g x a b := by
  -- BEGIN PROOF
  intro hm
  have ho : dynRay g u r ∈ outside c :=
    h.left.chart.bijective.mapsTo (ray_arg hu hr).1
  have hi : dynRay g u r ∈ raySector g x (direction a) (direction b) ∩ outside c :=
    ⟨hm, ho⟩
  rw [sector_chart h ha hb] at hi
  obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ := hi
  exact hn t ht (he t s hs hts)
  -- END PROOF

end LeanLibrary.CharacteristicBoundary
