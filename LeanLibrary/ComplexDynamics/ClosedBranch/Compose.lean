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

theorem regular_composite {f j : ℂ → ℂ} {S T : Set ℂ} (h : RegularOnClosure f T)
    (k : RegularOnClosure j S) (hc : Continuous f) :
    RegularOnClosure (j ∘ f) (pullDomain f T S) := by
  -- BEGIN PROOF
  have hsub : closure (pullDomain f T S) ⊆ closure T :=
    closure_mono inter_subset_left
  have hm : MapsTo f (closure (pullDomain f T S)) (closure S) := by
    have hpre : pullDomain f T S ⊆ f ⁻¹' closure S :=
      fun _ hz => subset_closure hz.2
    exact closure_minimal hpre (isClosed_closure.preimage hc)
  refine ⟨fun z hz => (k.analytic _ (hm hz)).comp (h.analytic z (hsub hz)), ?_, ?_⟩
  · intro y hy z hz he
    exact h.injective (hsub hy) (hsub hz) (k.injective (hm hy) (hm hz) he)
  · intro z hz
    rw [deriv_comp z (k.analytic _ (hm hz)).differentiableAt
      (h.analytic z (hsub hz)).differentiableAt]
    exact mul_ne_zero (k.regular _ (hm hz)) (h.regular _ (hsub hz))
  -- END PROOF

end LeanLibrary.ClosedBranch
