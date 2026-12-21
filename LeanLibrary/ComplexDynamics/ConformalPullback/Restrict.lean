module

public import LeanLibrary.ComplexDynamics.ConformalPullback.Defs

public section

namespace LeanLibrary.ConformalPullback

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

theorem pull_conformal {f : ℂ → ℂ} {T V S : Set ℂ} (h : ConformalOn f T V)
    (hi : S ⊆ V) (ho : IsOpen S) : ConformalOn f (pullDomain f T S) S := by
  -- BEGIN PROOF
  have hs : pullDomain f T S ⊆ T := inter_subset_left
  refine ⟨h.analytic.continuousOn.isOpen_inter_preimage h.source ho, ho,
    h.analytic.mono hs, fun z hz => h.regular z (hs hz), ?_⟩
  refine ⟨fun _ hz => hz.2, h.bijective.injOn.mono hs, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := h.bijective.surjOn (hi hz)
  exact ⟨y, ⟨hy, hz⟩, rfl⟩
  -- END PROOF

end LeanLibrary.ConformalPullback
