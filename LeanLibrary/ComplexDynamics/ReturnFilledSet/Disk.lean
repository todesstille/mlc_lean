module

public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Defs

public section

namespace LeanLibrary.ReturnFilledSet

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

theorem outside_impossible {f : ℂ → ℂ} {N S : Set ℂ} {x z : ℂ} (hx : x ∈ closure S)
    (he : ∃ r, ExpandingDisk f x r ∧ closure N ⊆ S ∪ ball x r)
    (hz : z ∈ staysIn f N) (ho : ∀ i : ℕ, f^[i] z ∉ closure S) : False := by
  -- BEGIN PROOF
  obtain ⟨r, hr, hN⟩ := he
  have hball : ∀ i : ℕ, f^[i] z ∈ ball x r := by
    intro i
    exact (hN (subset_closure (hz i))).resolve_left (fun hi => ho i (subset_closure hi))
  have hzx := stays_at_vertex hr hball
  exact ho 0 (by simpa only [Function.iterate_zero_apply, hzx] using hx)
  -- END PROOF

end LeanLibrary.ReturnFilledSet
