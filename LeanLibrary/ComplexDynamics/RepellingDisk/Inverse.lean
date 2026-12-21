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

theorem shrinks_to_center {f : ℂ → ℂ} {x z : ℂ} {r δ : ℝ} (h : ExpandingDisk f x r)
    (hz : z ∈ ball x r) (hd : 0 < δ) (hf : f z ∈ closedBall x δ) : z ∈ ball x δ := by
  -- BEGIN PROOF
  obtain ⟨L, hL, hg⟩ := h.growth
  apply mem_ball.mpr
  by_contra! hδ
  have he : δ < L * dist z x := by
    calc
      δ = 1 * δ := (one_mul δ).symm
      _ < L * δ := mul_lt_mul_of_pos_right hL hd
      _ ≤ L * dist z x := mul_le_mul_of_nonneg_left hδ (zero_lt_one.trans hL).le
  exact he.not_ge ((hg z hz).trans (mem_closedBall.mp hf))
  -- END PROOF

end LeanLibrary.RepellingDisk
