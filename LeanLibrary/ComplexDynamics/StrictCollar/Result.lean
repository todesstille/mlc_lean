module

public import LeanLibrary.ComplexDynamics.StrictCollar.Edge
public import LeanLibrary.ComplexDynamics.StrictCollar.Drop
public import LeanLibrary.ComplexDynamics.StrictCollar.Disk
public import LeanLibrary.ComplexDynamics.StrictCollar.Base
public import LeanLibrary.ComplexDynamics.StrictCollar.Pull

public section
noncomputable section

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

theorem strict_collar {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U N : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N) :
    ∃ L : Set ℂ, IsCompact L ∧ sectorBase c x g a b ⊆ interior L ∧
      filledHull L ⊆ sheetTarget c m N ∧ StrictPull ((quadraticMap c)^[m+1]) N L := by
  obtain ⟨ho,hi⟩ := sheet_target h k
  obtain ⟨δ,hd,h1,hf⟩ := small_collars h.gap ho hi
  obtain ⟨η,he,h2,hs⟩ := low_sector_edge h.gap hd
  refine ⟨_,collar_compact h.gap.landing.left.chart x (characteristicSector g x a b)
    δ (h2.trans h1),base_inside_collar h.gap hd he,hf η h2,?_⟩
  apply collar_pull h k hd (h2.trans h1) hs (fun _ hz => strict_height_drop he hz)
  intro z hz hm
  obtain ⟨r,hr,hb⟩ := k.expands
  exact disk_pull hd ⟨r,hr,hb hz⟩ hm

end LeanLibrary.StrictCollar
