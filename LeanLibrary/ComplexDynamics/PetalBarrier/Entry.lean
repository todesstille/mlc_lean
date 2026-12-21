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

theorem score_of_real {q : ℕ} {v A : ℂ} {K : ℝ} (ha : A ≠ 0) (hv : v ≠ 0)
    (he : K < (petalRecip q A v).re) : 0 < petalScore q A K 0 v := by
  -- BEGIN PROOF
  let w := petalMonomial q A v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (monomial_nonzero ha hv q)
  change K < w⁻¹.re at he
  rw [Complex.inv_re, ← Complex.sq_norm] at he
  change 0 < max (w.re - K * ‖w‖ ^ 2) (0 - 4 * ‖w‖)
  exact (sub_pos.mpr ((lt_div_iff₀ (pow_pos hw 2)).mp he)).trans_le (le_max_left _ _)
  -- END PROOF

end LeanLibrary.PetalBarrier
