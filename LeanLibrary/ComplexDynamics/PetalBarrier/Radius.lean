module

public import LeanLibrary.ComplexDynamics.PetalBarrier.Defs

public section

namespace LeanLibrary.PetalBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier

theorem positive_small {K t δ : ℝ} {w : ℂ} (hd : 0 < δ) (hk : 1 < K*δ) (ht : t < δ)
    (he : 0 ≤ max (w.re-K*‖w‖^2) (t-4*‖w‖)) : ‖w‖ < δ := by
  -- BEGIN PROOF
  by_contra hn
  have hw : δ ≤ ‖w‖ := le_of_not_gt hn
  have hK : 0 < K := by
    by_contra hneg
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hneg) hd.le
    linarith
  have hprod := hk.trans_le (mul_le_mul_of_nonneg_left hw hK.le)
  have hmul := mul_lt_mul_of_pos_right hprod (hd.trans_le hw)
  have hre : w.re - K * ‖w‖ ^ 2 < 0 := by
    nlinarith only [hmul, Complex.re_le_norm w]
  have htime : t - 4 * ‖w‖ < 0 := by linarith
  exact (not_lt_of_ge he) (max_lt hre htime)
  -- END PROOF

end LeanLibrary.PetalBarrier
