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

theorem thin_base {c x : ℂ} {S : Set ℂ} (hx : x ∈ closure S) (i : ℕ) (hi : 0 < thinLevel i) :
    closure S ∩ filled c ⊆ shrinkingCollar c x S i := by
  -- BEGIN PROOF
  rintro z ⟨hz, hf⟩
  refine ⟨Or.inl hz, ?_⟩
  change potential c z ≤ thinLevel i
  rw [potential_zero.mpr hf]
  exact hi.le
  -- END PROOF

end LeanLibrary.SectorCollars
