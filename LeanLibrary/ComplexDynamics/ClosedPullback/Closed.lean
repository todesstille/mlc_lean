module

public import LeanLibrary.ComplexDynamics.ClosedPullback.Defs

public section

namespace LeanLibrary.ClosedPullback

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
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing
open LeanLibrary.PrimaryFourRays
open LeanLibrary.TrappedReturn
open LeanLibrary.ClosedReturnMap

theorem closed_lift_connect {f : ℂ → ℂ} {U V S : Set ℂ} (hf : IsClosedMap f)
    (hu : IsClosed U) (hb : BijOn f U V) (hs : IsConnected S) (hi : S ⊆ V) :
    IsConnected (pullDomain f U S) := by
  -- BEGIN PROOF
  classical
  let e : U ≃ V := hb.equiv f
  have he (z : U) : (e z : ℂ) = f z := rfl
  have hclosed : IsClosedMap e := hf.mapsToRestrict hu hb.mapsTo
  have hcont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    rw [← e.image_eq_preimage_symm]
    exact hclosed C hC
  let incl : S → V := fun z => ⟨z, hi z.property⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  let lift : S → ℂ := fun z => (e.symm (incl z) : ℂ)
  have heq : Set.range lift = pullDomain f U S := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(e.symm (incl s)).property, ?_⟩
      change f (e.symm (incl s)) ∈ S
      rw [← he, e.apply_symm_apply]
      exact s.property
    · rintro ⟨hzU, hzS⟩
      refine ⟨⟨f z, hzS⟩, ?_⟩
      have hl : incl ⟨f z, hzS⟩ = e ⟨z, hzU⟩ := Subtype.ext rfl
      change (e.symm (incl ⟨f z, hzS⟩) : ℂ) = z
      rw [hl, e.symm_apply_apply]
  let : ConnectedSpace S := Subtype.connectedSpace hs
  rw [← heq]
  exact isConnected_range (continuous_subtype_val.comp (hcont.comp hincl))
  -- END PROOF

end LeanLibrary.ClosedPullback
