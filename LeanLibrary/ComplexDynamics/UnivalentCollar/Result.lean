module

public import LeanLibrary.ComplexDynamics.UnivalentCollar.Analytic
public import LeanLibrary.ComplexDynamics.UnivalentCollar.Compact
public import LeanLibrary.ComplexDynamics.UnivalentCollar.Extend
public import LeanLibrary.ComplexDynamics.UnivalentCollar.Depth
public import LeanLibrary.ComplexDynamics.UnivalentCollar.Select
public import LeanLibrary.ComplexDynamics.UnivalentCollar.Identify

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem sheet_chart (h : ClosedReturn c g x a b m U y) : ∃ E, SheetChart c m U E :=
  chart_on_sheet h (low_sheet_compact h) (entire_iterate c m)

theorem low_sheet_test {z : ℂ} {E : Set ℂ} (h : ClosedReturn c g x a b m U y)
    (he : SheetChart c m U E) (hz : z ∈ E) (ht : potential c z ≤ 1)
    (hs : (quadraticMap c)^[m+1] z ∈ closure (characteristicSector g x a b)) :
    z ∈ closure U := by
  obtain ⟨v,hv,hp⟩ := pick_closed_sheet h hs
  exact unique_low_sheet he hz hv (equal_iterate_height hp) ht hp

end LeanLibrary.UnivalentCollar
