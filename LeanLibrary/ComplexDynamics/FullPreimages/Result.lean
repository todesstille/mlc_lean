module

public import LeanLibrary.ComplexDynamics.FullPreimages.Buffer
public import LeanLibrary.ComplexDynamics.FullPreimages.Image
public import LeanLibrary.ComplexDynamics.FullPreimages.Frontier
public import LeanLibrary.ComplexDynamics.FullPreimages.NoHole
public import LeanLibrary.ComplexDynamics.FullPreimages.Bounded

public section
noncomputable section

namespace LeanLibrary.FullPreimages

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

theorem full_preimage {f : ℂ → ℂ} {V : Set ℂ}
    (hp : IsProperMap f) (ho : IsOpenMap f) (hv : FullDomain V) :
    filledHull (f ⁻¹' V) ⊆ f ⁻¹' V := by
  intro z hz
  by_contra hn
  obtain ⟨B,hb,hi,hk,ha⟩ := hole_buffer (hv.opened.preimage hp.continuous) hn hz
  exact hn (image_excludes_hole hv.full hi (image_bounded hp.continuous hk)
    (image_inside_target ho hp.isClosedMap hb ha))

theorem return_domain_full {c : ℂ} {n : ℕ} {U V : Set ℂ}
    (h : DegreeTwoOn ((quadraticMap c)^[n]) U V c) (hv : FullDomain V) : FullDomain U := by
  obtain ⟨z,hz⟩ := h.connected.nonempty
  have hp := iterate_proper c n
  have hh := LeanLibrary.FullPlaneDomains.full_component (hv.opened.preimage hp.continuous)
    (preimage_bounded hp hv.bounded) (full_preimage hp (iterate_open c n) hv) (h.maps hz)
  rw [return_component h hz] at hh
  exact hh

end LeanLibrary.FullPreimages
