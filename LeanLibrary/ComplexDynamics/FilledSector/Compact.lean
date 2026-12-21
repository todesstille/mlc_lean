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

theorem base_compact (c x : ℂ) (g : ℂ → ℂ) (a b : ℝ) : IsCompact (sectorBase c x g a b) := by
  -- BEGIN PROOF
  exact (filled_compact c).inter_left isClosed_closure
  -- END PROOF

end LeanLibrary.FilledSector
