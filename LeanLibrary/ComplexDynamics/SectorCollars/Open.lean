module

public import LeanLibrary.ComplexDynamics.SectorCollars.Defs

public section

namespace LeanLibrary.SectorCollars

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization

theorem collar_inside {c x z : ℂ} {S : Set ℂ} {δ η : ℝ}
    (ho : IsOpen S) (hi : z ∈ S ∪ ball x δ) (he : potential c z < η) :
    z ∈ interior (collar c x S δ η) := by
  -- BEGIN PROOF
  have hs : IsOpen ((S ∪ ball x δ) ∩ {w : ℂ | potential c w < η}) :=
    (ho.union isOpen_ball).inter (isOpen_lt (continuous_potential c) continuous_const)
  apply interior_maximal _ hs (show z ∈ (S ∪ ball x δ) ∩ {w : ℂ | potential c w < η} from ⟨hi, he⟩)
  rintro w ⟨hw | hw, hp⟩
  · exact ⟨Or.inl (subset_closure hw), show potential c w ≤ η from le_of_lt (show potential c w < η from hp)⟩
  · exact ⟨Or.inr (ball_subset_closedBall hw), show potential c w ≤ η from le_of_lt (show potential c w < η from hp)⟩
  -- END PROOF

end LeanLibrary.SectorCollars
