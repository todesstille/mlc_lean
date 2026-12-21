module

public import LeanLibrary.ComplexDynamics.SimplePhases.Equal
public import LeanLibrary.ComplexDynamics.SimplePhases.Different
public import LeanLibrary.ComplexDynamics.SimplePhases.Period
public import LeanLibrary.ComplexDynamics.SimplePhases.Connected
public import LeanLibrary.ComplexDynamics.SimplePhases.Rotation
public import LeanLibrary.ComplexDynamics.SimplePhases.Transfer

public section
noncomputable section

namespace LeanLibrary.SimplePhases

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
open LeanLibrary.IntermediateImages
open LeanLibrary.PhaseCoincidence

theorem simple_phases {c x : ℂ} {X : Set ℂ} {n : ℕ} (h : PhaseCycle c X n x)
    (hc : IsConnected X) (hx : minimalPeriod (quadraticMap c) x = n ∨ IsConnected (X \ {x})) :
    SimplePhases c X n := by
  intro i j hi hj hn
  by_cases he : (quadraticMap c)^[i] x = (quadraticMap c)^[j] x
  · rw [same_phase_vertex h hi hj hn he]
    exact phase_connected (hx.resolve_left (fun ht => exact_vertices ht hi hj hn he)) i
  · rw [different_phase_vertices h hi hj hn he]
    exact phase_connected hc i

theorem simple_renormalization {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U)
    (hx : minimalPeriod (quadraticMap c) x = m+1 ∨ IsConnected (trapped c (m+1) U \ {x})) :
    SimplyRenormalizable (m+1) c :=
  simple_restriction h hr hc (simple_rotate (trapped_onto h)
    (simple_phases (trapped_cycle h) (trapped_connected h hc) hx))

end LeanLibrary.SimplePhases
