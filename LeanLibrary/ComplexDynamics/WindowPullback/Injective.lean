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

theorem sheet_window_exact {c : ℂ} {T S E W : Set ℂ} (ht : InjOn (quadraticMap c) T) (hi : E ⊆ T)
    (hs : S ∩ outside c = W) (he : quadraticMap c '' E = W)
    (ho : E ⊆ outside c) : pullDomain (quadraticMap c) T S ∩ outside c = E := by
  -- BEGIN PROOF
  apply Subset.antisymm
  · intro z hz
    have hm : quadraticMap c z ∈ S ∩ outside c :=
      ⟨hz.1.2, (outside_invariant c z).mpr hz.2⟩
    rw [hs, ← he] at hm
    obtain ⟨w, hw, hwz⟩ := hm
    exact (ht (hi hw) hz.1.1 hwz) ▸ hw
  · intro z hz
    have hm := mem_image_of_mem (quadraticMap c) hz
    rw [he, ← hs] at hm
    exact ⟨⟨hi hz, hm.1⟩, ho hz⟩
  -- END PROOF

end LeanLibrary.WindowPullback
