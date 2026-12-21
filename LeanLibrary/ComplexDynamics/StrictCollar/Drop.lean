module

public import LeanLibrary.ComplexDynamics.StrictCollar.Defs

public section

namespace LeanLibrary.StrictCollar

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

theorem strict_height_drop {m : ℕ} {c z : ℂ} {η : ℝ} (he : 0 < η)
    (ht : potential c ((quadraticMap c)^[m+1] z) ≤ η) : potential c z < η := by
  -- BEGIN PROOF
  rw [quadratic_height] at ht
  have hp : (1 : ℝ) < 2 ^ (m+1) :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero m)
  refine lt_of_not_ge fun hge => ?_
  have hlt : η < (2 : ℝ) ^ (m+1) * η := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hp he
  exact (not_lt_of_ge ht) (hlt.trans_le (mul_le_mul_of_nonneg_left hge (zero_le_one.trans hp.le)))
  -- END PROOF

end LeanLibrary.StrictCollar
