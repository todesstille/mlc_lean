module

public import LeanLibrary.ComplexDynamics.ConnectedSublevel.Defs

public section

namespace LeanLibrary.ConnectedSublevel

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
open LeanLibrary.ClosedPullback
open LeanLibrary.ExternalPotential

theorem extend_cover {A B S : Set ℂ} {f : ℂ → ℝ} {t : ℝ}
    (hs : IsPreconnected S) (hf : Continuous f) (ha : IsOpen A) (hb : IsOpen B)
    (hi : lowPart S f t ⊆ A ∪ B) (hd : lowPart S f t ∩ (A ∩ B) = ∅)
    (ht : levelPart S f t ⊆ A) :
    lowPart S f t ⊆ A ∨ lowPart S f t ⊆ B := by
  -- BEGIN PROOF
  have hcover : S ⊆ (A ∪ {z | t < f z}) ∪ (B ∩ {z | f z < t}) := by
    intro z hz
    rcases lt_trichotomy (f z) t with hl | he | hg
    · rcases hi ⟨hz, hl.le⟩ with hzA | hzB
      · exact Or.inl (Or.inl hzA)
      · exact Or.inr ⟨hzB, hl⟩
    · exact Or.inl (Or.inl (ht ⟨hz, he⟩))
    · exact Or.inl (Or.inr hg)
  have hsep : S ∩ ((A ∪ {z | t < f z}) ∩ (B ∩ {z | f z < t})) = ∅ := by
    refine subset_empty_iff.mp ?_
    rintro z ⟨hz, hzA | hg, hzB, hl⟩
    · have hl' : f z < t := hl
      have hbad : z ∈ lowPart S f t ∩ (A ∩ B) := ⟨⟨hz, hl'.le⟩, hzA, hzB⟩
      rwa [hd] at hbad
    · have hl' : f z < t := hl
      exact (not_lt_of_ge hl'.le hg).elim
  have he := isPreconnected_iff_subset_of_disjoint.mp hs _ _
    (ha.union (isOpen_lt continuous_const hf))
    (hb.inter (isOpen_lt hf continuous_const)) hcover hsep
  exact he.imp (fun h z hz => (h hz.1).resolve_right (not_lt_of_ge hz.2))
    (fun h z hz => (h hz.1).1)
  -- END PROOF

end LeanLibrary.ConnectedSublevel
