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

theorem growth_orbit {f : ℂ → ℂ} {x z : ℂ} {L r : ℝ} (hl : 1 < L)
    (he : ∀ w ∈ ball x r, L * dist w x ≤ dist (f w) x)
    (hs : ∀ i : ℕ, f^[i] z ∈ ball x r) (i : ℕ) :
    L^i * dist z x ≤ dist (f^[i] z) x := by
  -- BEGIN PROOF
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        (L * L ^ i) * dist z x = L * (L ^ i * dist z x) := mul_assoc _ _ _
        _ ≤ L * dist (f^[i] z) x := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ dist (f (f^[i] z)) x := he _ (hs i)
  -- END PROOF

end LeanLibrary.RepellingDisk
