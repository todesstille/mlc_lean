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

theorem collar_pull {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U N : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N)
    {δ η : ℝ} (hd : 0 < δ) (hl : η ≤ 1)
    (hs : ∀ z ∈ closure (characteristicSector g x a b), potential c z ≤ η →
        z ∈ characteristicSector g x a b ∪ ball x δ)
    (ht : ∀ z, potential c ((quadraticMap c)^[m+1] z) ≤ η → potential c z < η)
    (hp : ∀ z ∈ closure N, (quadraticMap c)^[m+1] z ∈ closedBall x δ →
      z ∈ characteristicSector g x a b ∪ ball x δ) :
    StrictPull ((quadraticMap c)^[m+1]) N (collar c x (characteristicSector g x a b) δ η) := by
  -- BEGIN PROOF
  intro z hz hmem
  have hh : potential c z < η := ht z hmem.2
  apply collar_inside (sector_is_open h.gap.landing) ?_ hh
  rcases hmem.1 with hS | hb
  · have hU := closed_sheet_inclusion h k hz (hh.le.trans hl) hS
    exact hs z hU.2 hh.le
  · exact hp z hz hb
  -- END PROOF

end LeanLibrary.StrictCollar
