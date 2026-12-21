module

public import LeanLibrary.ComplexDynamics.SheetTarget.Closed
public import LeanLibrary.ComplexDynamics.SheetTarget.Open
public import LeanLibrary.ComplexDynamics.SheetTarget.Cover
public import LeanLibrary.ComplexDynamics.SheetTarget.Base
public import LeanLibrary.ComplexDynamics.SheetTarget.Preimage
public import LeanLibrary.ComplexDynamics.SheetTarget.Degree

public section
noncomputable section

namespace LeanLibrary.SheetTarget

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U N : Set ℂ}

theorem sheet_target (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N) :
    IsOpen (sheetTarget c m N) ∧ sectorBase c x g a b ⊆ sheetTarget c m N :=
  ⟨target_open k.opened (quadratic_closed c),
    target_base (frontier_free h k) (cover_roots h k)⟩

theorem degree_on_target {S V : Set ℂ} (k : SheetNeighborhood c x m U S N)
    (ho : IsOpen V) (hs : IsConnected V) (hc : c ∈ V) (hi : V ⊆ sheetTarget c m N) :
    DegreeTwoOn ((quadraticMap c)^[m+1]) (N ∩ ((quadraticMap c)^[m+1]) ⁻¹' V) V c :=
  restricted_degree k ho hs hc (target_covers hi)

end LeanLibrary.SheetTarget
