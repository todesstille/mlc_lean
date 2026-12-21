module

public import LeanLibrary.ComplexDynamics.BufferedReturn.Contain
public import LeanLibrary.ComplexDynamics.BufferedReturn.Choose
public import LeanLibrary.ComplexDynamics.BufferedReturn.Pull
public import LeanLibrary.ComplexDynamics.BufferedReturn.Compact
public import LeanLibrary.ComplexDynamics.BufferedReturn.Pack

public section
noncomputable section

namespace LeanLibrary.BufferedReturn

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

theorem buffered_return {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U N : Set ℂ}
    (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N)
    (hc : c ∈ trapped c (m+1) U) :
    ∃ D V, BufferedMap c (m+1) D V ∧ trapped c (m+1) U ⊆ D ∧ D ⊆ N := by
  obtain ⟨L,hl,hb,hi,hs⟩ := strict_collar h k
  have ht := trapped_in_sheet h k
  obtain ⟨V,hv,hc',hK,hw,he⟩ := select_component hl (trapped_connected h hc) hc
    (fun _ hz => hb (ht hz).2)
  have hg := degree_on_target k hv.opened hv.connected hc' (hw.trans (interior_subset.trans hi))
  have hd := trap_before_return (N := N) (fun _ hz => (ht hz).1) hK
  have hf := strict_component (collar_strict_hull k hl hi hs) he hw (hd hc) hg.connected
  exact ⟨_,V,bounded_degree hg hv hf,hd,inter_subset_left⟩

end LeanLibrary.BufferedReturn
