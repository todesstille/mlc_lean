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

theorem conformal_compact {f : ℂ → ℂ} {U V K : Set ℂ} (h : ConformalOn f U V)
    (hi : ContinuousOn (invFunOn f U) V) (hk : IsCompact K) (hs : K ⊆ V) :
    IsCompact (pullDomain f U K) := by
  -- BEGIN PROOF
  have he : pullDomain f U K = invFunOn f U '' K := by
    ext z
    constructor
    · rintro ⟨hzU, hzK⟩
      exact ⟨f z, hzK, h.bijective.injOn.leftInvOn_invFunOn hzU⟩
    · rintro ⟨w, hwK, rfl⟩
      have hwV := hs hwK
      refine ⟨h.bijective.surjOn.mapsTo_invFunOn hwV, ?_⟩
      change f (invFunOn f U w) ∈ K
      rwa [h.bijective.surjOn.rightInvOn_invFunOn hwV]
  rw [he]
  exact hk.image_of_continuousOn (hi.mono hs)
  -- END PROOF

end LeanLibrary.ConformalPullback
