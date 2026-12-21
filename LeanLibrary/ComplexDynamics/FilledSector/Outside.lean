module

public import LeanLibrary.ComplexDynamics.FilledSector.Defs

public section

namespace LeanLibrary.FilledSector

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn

theorem opposite_disjoint {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) :
    Disjoint (closure (characteristicSector g x a b)) (oppositeSide g x a b) := by
  -- BEGIN PROOF
  have ho : IsOpen (oppositeSide g x a b) := sector_is_open (reverse_data h.landing)
  have hd : Disjoint (characteristicSector g x a b) (oppositeSide g x a b) :=
    sector_disjoint g x (direction a) (direction b)
  have hs : characteristicSector g x a b ⊆ (oppositeSide g x a b)ᶜ :=
    fun _ hz hw => Set.disjoint_left.mp hd hz hw
  exact Set.disjoint_left.mpr fun _ hz hw => closure_minimal hs ho.isClosed_compl hz hw
  -- END PROOF

end LeanLibrary.FilledSector
