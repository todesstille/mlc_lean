module

public import LeanLibrary.ComplexDynamics.IntermediateImages.Map
public import LeanLibrary.ComplexDynamics.IntermediateImages.Advance
public import LeanLibrary.ComplexDynamics.IntermediateImages.Iteration
public import LeanLibrary.ComplexDynamics.IntermediateImages.Connected
public import LeanLibrary.ComplexDynamics.IntermediateImages.Closure
public import LeanLibrary.ComplexDynamics.IntermediateImages.Vertex

public section
noncomputable section

namespace LeanLibrary.IntermediateImages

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
open LeanLibrary.FilledCollar
open LeanLibrary.ParameterRayCuts
open LeanLibrary.FullPlaneDomains
open LeanLibrary.FullTrappedSet LeanLibrary.ProperComponent
open LeanLibrary.FullPreimages
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnConnectivity LeanLibrary.FullPlaneDomains
open LeanLibrary.BufferedReturn
open LeanLibrary.ReturnFilledSet
open LeanLibrary.PolynomialLikeReturn
open LeanLibrary.ConformalTarget
open LeanLibrary.CriticalPhase
open LeanLibrary.ClosedPullback
open LeanLibrary.CriticalRenormalization
open LeanLibrary.CharacteristicBoundary LeanLibrary.ReturnPieces LeanLibrary.AngularWindows LeanLibrary.WindowSide LeanLibrary.WindowPullback

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m i : ℕ} {U : Set ℂ}

theorem intermediate_image (h : ClosedReturn c g x a b m U y)
    (hl : 0 < i) (hu : i ≤ m) : phase c U i ⊆ oppositeSector g x a b := by
  have hh := h.gap
  have ho := return_disjoint (phase_remainder h.result.degree.maps (by omega : i ≤ m+1))
    (boundary_avoids hh (by omega))
  have hi := propagate_left (c := c) hh.lower (left_window h.piece)
    (fun _ _ _ he => window_advances hh.landing.left.chart he) i
  exact window_outside hh.landing hh.lower hh.upper (stage_scale hh.lower m i).1
    (phase_preconnected h.result.degree.connected i) ho hi (hh.first i hl hu)
    (orbit_avoids hh (by omega : i ≤ m+1) zero_lt_one).1

theorem initial_intersection (h : ClosedReturn c g x a b m U y)
    (hl : 0 < i) (hu : i ≤ m) :
    trapped c (m+1) U ∩ phase c (trapped c (m+1) U) i ⊆ {x} :=
  only_vertex h (phase_closed_side trapped_inside (base_sector h.gap).2
    (sector_disjoint _ _ _ _) (intermediate_image h hl hu))

end LeanLibrary.IntermediateImages
