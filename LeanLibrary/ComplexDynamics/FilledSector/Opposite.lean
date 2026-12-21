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

theorem opposite_connected {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) : IsConnected (oppositeSide g x a b) := by
  -- BEGIN PROOF
  exact (sector_domain (reverse_data h.landing) (width_reverse (direction_width h.lower h.upper))).1
  -- END PROOF

end LeanLibrary.FilledSector
