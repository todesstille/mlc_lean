module

public import LeanLibrary.ComplexDynamics.UnivalentCollar.Defs

public section

namespace LeanLibrary.UnivalentCollar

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
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage

theorem unique_low_sheet {c v z : ℂ} {m : ℕ} {U E : Set ℂ}
    (he : SheetChart c m U E) (hz : z ∈ E) (hv : v ∈ closure U)
    (hi : potential c v = potential c z) (ht : potential c z ≤ 1)
    (hp : (quadraticMap c)^[m] v = (quadraticMap c)^[m] z) : z ∈ closure U := by
  -- BEGIN PROOF
  have hlow : v ∈ lowSheet c U := ⟨hv, show potential c v ≤ 1 from hi.trans_le ht⟩
  have hvz : v = z := he.chart.bijective.injOn (he.contains hlow) hz hp
  exact hvz ▸ hv
  -- END PROOF

end LeanLibrary.UnivalentCollar
