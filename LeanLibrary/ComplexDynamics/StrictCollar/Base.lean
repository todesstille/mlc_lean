module

public import LeanLibrary.ComplexDynamics.StrictCollar.Defs

public section

namespace LeanLibrary.StrictCollar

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
open LeanLibrary.UnivalentCollar
open LeanLibrary.OrbitCut
open LeanLibrary.RepellingDisk
open LeanLibrary.SheetNeighborhood
open LeanLibrary.SheetTarget

theorem base_inside_collar {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    sectorBase c x g a b ⊆ interior (collar c x (characteristicSector g x a b) δ η) := by
  -- BEGIN PROOF
  intro z hz
  have hp : potential c z = 0 := potential_zero.mpr hz.2
  apply collar_inside (sector_is_open h.landing) ?_ (hp ▸ he)
  rcases filled_sector_closure h.landing hz.2 hz.1 with hzx | hs
  · exact Or.inr (hzx.symm ▸ mem_ball_self hd)
  · exact Or.inl hs
  -- END PROOF

end LeanLibrary.StrictCollar
