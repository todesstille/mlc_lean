module

public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Buffer
public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Core
public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Sector
public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Branch
public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Reverse
public import LeanLibrary.ComplexDynamics.SheetNeighborhood.Exclude

public section
noncomputable section

namespace LeanLibrary.SheetNeighborhood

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem sheet_neighborhood (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) :
    ∃ N, SheetNeighborhood c x m U (characteristicSector g x a b) N := by
  obtain ⟨E,he⟩ := sheet_chart h
  obtain ⟨r,hg⟩ := return_disk h.gap hr
  obtain ⟨hk,hi⟩ := sheet_part (c := c) U
  have ho : IsOpen (characteristicSector g x a b) := sector_is_open h.gap.landing
  obtain ⟨N,hn,hb,hs,hc⟩ := bounded_buffer hk (he.chart.source.inter (ho.union isOpen_ball))
    (subset_inter (hi.trans he.contains) (sheet_location h hg.positive))
  exact ⟨N,hn,hb,hs,⟨E,he,fun _ hz => (hc hz).1⟩,r,hg,fun _ hz => (hc hz).2⟩

theorem frontier_free {N : Set ℂ} (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N) :
    Disjoint (((quadraticMap c)^[m+1]) '' frontier N) (sectorBase c x g a b) :=
  sheet_frontier_free h k (fun _ hz ht hs => (closed_sheet_inclusion h k hz ht hs).1)

end LeanLibrary.SheetNeighborhood
