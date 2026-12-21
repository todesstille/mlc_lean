module

public import LeanLibrary.ComplexDynamics.UnivalentCollar.Defs

public section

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

theorem pick_closed_sheet {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ} {z : ℂ}
    (h : ClosedReturn c g x a b m U y)
    (hs : (quadraticMap c)^[m+1] z ∈ closure (characteristicSector g x a b)) :
    ∃ v ∈ closure U, (quadraticMap c)^[m] v = (quadraticMap c)^[m] z := by
  -- BEGIN PROOF
  apply (closed_branch_bijective h).surjOn
  change quadraticMap c ((quadraticMap c)^[m] z) ∈ closure (characteristicSector g x a b)
  rwa [iterate_succ_apply'] at hs
  -- END PROOF

end LeanLibrary.UnivalentCollar
