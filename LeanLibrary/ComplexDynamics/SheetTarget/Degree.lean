module

public import LeanLibrary.ComplexDynamics.SheetTarget.Defs

public section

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

theorem restricted_degree {c x : ℂ} {m : ℕ} {N S U V : Set ℂ}
    (k : SheetNeighborhood c x m U S N) (ho : IsOpen V) (hs : IsConnected V) (hc : c ∈ V)
    (hi : (quadraticMap c) ⁻¹' V ⊆ ((quadraticMap c)^[m]) '' N) :
    DegreeTwoOn ((quadraticMap c)^[m+1]) (N ∩ ((quadraticMap c)^[m+1]) ⁻¹' V) V c := by
  -- BEGIN PROOF
  have hQ : Continuous (quadraticMap c) := (differentiable_quadraticMap c).continuous
  have hd := iterate_degree (pull_conformal (restrict_chart k) hi (ho.preimage hQ)) ho hs hc
  have he : pullDomain ((quadraticMap c)^[m]) N ((quadraticMap c) ⁻¹' V) =
      N ∩ ((quadraticMap c)^[m + 1]) ⁻¹' V := by
    rw [pullDomain, iterate_succ', preimage_comp]
  rwa [he] at hd
  -- END PROOF

end LeanLibrary.SheetTarget
