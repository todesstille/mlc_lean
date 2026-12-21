module

public import LeanLibrary.ComplexDynamics.RepellingDisk.Defs

public section

namespace LeanLibrary.RepellingDisk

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

theorem repelling_ratio {f : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ f x)
    (hd : 1 < ‖deriv f x‖) : ∃ L : ℝ, 1 < L ∧ ∀ᶠ z in 𝓝[≠] x, L < ‖slope f x z‖ := by
  -- BEGIN PROOF
  obtain ⟨L, hL, hD⟩ := exists_between hd
  exact ⟨L, hL, ha.differentiableAt.hasDerivAt.tendsto_slope.norm.eventually (Ioi_mem_nhds hD)⟩
  -- END PROOF

end LeanLibrary.RepellingDisk
