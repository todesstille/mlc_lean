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

theorem negative_score {q : ℕ} {v A : ℂ} {K t : ℝ} (ha : A ≠ 0) (hv : v ≠ 0) :
    petalScore q A K t v < 0 ↔
      (petalRecip q A v).re < K ∧ t*‖petalRecip q A v‖ < 4 := by
  -- BEGIN PROOF
  let w := petalMonomial q A v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (monomial_nonzero ha hv q)
  change max (w.re - K * ‖w‖^2) (t - 4 * ‖w‖) < 0 ↔
    w⁻¹.re < K ∧ t * ‖w⁻¹‖ < 4
  rw [max_lt_iff, sub_neg, sub_neg, Complex.inv_re, ← Complex.sq_norm, norm_inv,
    div_lt_iff₀ (pow_pos hw 2), mul_inv_lt_iff₀ hw]
  -- END PROOF

end LeanLibrary.PetalBarrier
