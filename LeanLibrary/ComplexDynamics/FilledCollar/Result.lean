module

public import LeanLibrary.ComplexDynamics.FilledCollar.Shell
public import LeanLibrary.ComplexDynamics.FilledCollar.Image
public import LeanLibrary.ComplexDynamics.FilledCollar.Bounded
public import LeanLibrary.ComplexDynamics.FilledCollar.Border
public import LeanLibrary.ComplexDynamics.FilledCollar.Contain
public import LeanLibrary.ComplexDynamics.FilledCollar.Safe

public section
noncomputable section

namespace LeanLibrary.FilledCollar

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
open LeanLibrary.StrictCollar

theorem strict_hull {f : ℂ → ℂ} {N L : Set ℂ} (ho : IsOpen N)
    (hb : Bornology.IsBounded N) (hc : Continuous f) (hl : IsClosed L)
    (hd : Disjoint (f '' frontier N) (filledHull L)) (hs : StrictPull f N L) :
    closure (N ∩ f ⁻¹' interior (filledHull L)) ⊆ interior (filledHull L) := by
  obtain ⟨ha,hb'⟩ := pull_open_bounded ho hb hc (filledHull L)
  exact hull_containment ha hb'
    (strict_shell hs (lift_shell ho hc hl.isClosed_filledHull hd) (hull_shell hl))

theorem collar_strict_hull {c x : ℂ} {m : ℕ} {U S N L : Set ℂ}
    (k : SheetNeighborhood c x m U S N) (hl : IsCompact L)
    (hi : filledHull L ⊆ sheetTarget c m N) (hs : StrictPull ((quadraticMap c)^[m+1]) N L) :
    closure (N ∩ ((quadraticMap c)^[m+1]) ⁻¹' interior (filledHull L)) ⊆
      interior (filledHull L) :=
  strict_hull k.opened k.bounded (continuous_iff_continuousAt.mpr fun z => (entire_iterate c (m+1) z).continuousAt)
    hl.isClosed (hull_frontier_free hi) hs

end LeanLibrary.FilledCollar
