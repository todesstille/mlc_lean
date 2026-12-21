module

public import LeanLibrary.ComplexDynamics.FullTrappedSet.Defs

public section

namespace LeanLibrary.FullTrappedSet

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
open LeanLibrary.ConnectedSublevel
open LeanLibrary.SectorTruncation
open LeanLibrary.DecreasingContinua
open LeanLibrary.ReturnHeights
open LeanLibrary.ReturnIntersection
open LeanLibrary.FiniteBoundary

theorem complement_connected {K E F : Set ℂ} (hk : IsClosed K) (he : IsConnected E)
    (hf : E = Fᶜ) (hi : K ⊆ F)
    (hp : ∀ B : Set ℂ, IsOpen B → B ⊆ F → frontier B ⊆ K → B ⊆ K)
    (hb : ∀ A B : Set ℂ, IsOpen A → IsOpen B → Kᶜ ⊆ A ∪ B → Kᶜ ∩ (A ∩ B) = ∅ →
      IsOpen (Kᶜ ∩ B) ∧ frontier (Kᶜ ∩ B) ⊆ K) : IsConnected Kᶜ := by
  -- BEGIN PROOF
  have hsub : E ⊆ Kᶜ := by
    rw [hf]
    exact compl_subset_compl.mpr hi
  refine ⟨he.nonempty.mono hsub, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  have stay (A B : Set ℂ) (ha : IsOpen A) (ho : IsOpen B)
      (hu : Kᶜ ⊆ A ∪ B) (hd : Kᶜ ∩ (A ∩ B) = ∅) (hEA : E ⊆ A) : Kᶜ ⊆ A := by
    have hBF : Kᶜ ∩ B ⊆ F := by
      rintro z ⟨hzK, hzB⟩
      by_contra hn
      have hzE : z ∈ E := by rwa [hf]
      have hbad : z ∈ Kᶜ ∩ (A ∩ B) := ⟨hzK, hEA hzE, hzB⟩
      rw [hd] at hbad
      exact hbad
    have hopen : IsOpen (Kᶜ ∩ B) := hk.isOpen_compl.inter ho
    have hBK := hp (Kᶜ ∩ B) hopen hBF (hb A B ha ho hu hd).2
    intro z hz
    exact (hu hz).resolve_right (fun hzB => hz (hBK ⟨hz, hzB⟩))
  intro A B ha hB hu hd
  have hE : E ∩ (A ∩ B) = ∅ :=
    subset_empty_iff.mp (hd ▸ inter_subset_inter_left (A ∩ B) hsub)
  rcases isPreconnected_iff_subset_of_disjoint.mp he.isPreconnected A B ha hB
      (hsub.trans hu) hE with hEA | hEB
  · exact Or.inl (stay A B ha hB hu hd hEA)
  · exact Or.inr (stay B A hB ha (union_comm A B ▸ hu) (inter_comm A B ▸ hd) hEB)
  -- END PROOF

end LeanLibrary.FullTrappedSet
