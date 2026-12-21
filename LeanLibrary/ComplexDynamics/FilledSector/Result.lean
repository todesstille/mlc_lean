module

public import LeanLibrary.ComplexDynamics.FilledSector.Outside
public import LeanLibrary.ComplexDynamics.FilledSector.Cover
public import LeanLibrary.ComplexDynamics.FilledSector.Opposite
public import LeanLibrary.ComplexDynamics.FilledSector.Overlap
public import LeanLibrary.ComplexDynamics.FilledSector.Compact
public import LeanLibrary.ComplexDynamics.FilledSector.Anchor

public section
noncomputable section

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

theorem base_full {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) : IsConnected (sectorBase c x g a b)ᶜ := by
  have he : (sectorBase c x g a b)ᶜ = outside c ∪ oppositeSide g x a b := by
    refine Subset.antisymm (cover_away h) ?_
    rintro z (hz | hz) hi
    · exact outside_iff.mp hz hi.2
    exact Set.disjoint_left.mp (opposite_disjoint h) hi.1 hz
  rw [he]
  exact (connected_exterior h.landing.left.chart).union (opposite_overlap h) (opposite_connected h)

end LeanLibrary.FilledSector
