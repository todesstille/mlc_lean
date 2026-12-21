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

theorem window_endpoints {g : ℂ → ℂ} {c : ℂ} {a b t r : ℝ} (h : ExteriorChart c g)
    (ha : a < b) (he : t = a ∨ t = b) (hr : 0 < r) :
    dynRay g (direction t) r ∈ closure (angularWindow g a b) := by
  -- BEGIN PROOF
  let f : ℝ → ℂ := fun s => dynRay g (direction s) r
  have ht : t ∈ closure (Ioo a b) := by
    rw [closure_Ioo ha.ne]
    rcases he with rfl | rfl
    · exact ⟨le_rfl, ha.le⟩
    · exact ⟨ha.le, le_rfl⟩
  have hsub : f '' Ioo a b ⊆ angularWindow g a b := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s, r), ⟨hs, hr⟩, rfl⟩
  have hf : Continuous f := angle_continuity h hr
  exact closure_mono hsub (image_closure_subset_closure_image hf (mem_image_of_mem f ht))
  -- END PROOF

end LeanLibrary.AngularWindows
