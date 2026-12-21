module

public import LeanLibrary.ComplexDynamics.DriftBarrier.Defs

public section

namespace LeanLibrary.DriftBarrier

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

theorem decrease_real {q : ℕ} {t K : ℝ} {W V : ℂ} (hq : 0 < q)
    (ht : 0 ≤ t) (ha : (q:ℝ)^2*t ≤ 1) (hk : 0 ≤ K) (hw : W.re ≤ K)
    (he : ‖V - ((1-(q:ℂ)^2*(t:ℂ))*W - (q:ℂ))‖ ≤ 1/2) : V.re < K := by
  -- BEGIN PROOF
  have hc : (1 - (q : ℂ)^2 * (t : ℂ)) = ((1 - (q : ℝ)^2 * t : ℝ) : ℂ) := by
    push_cast
    rfl
  have hh := (Complex.re_le_norm _).trans he
  rw [hc] at hh
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, sub_zero] at hh
  have hp : 0 ≤ (q : ℝ)^2 * t := mul_nonneg (sq_nonneg _) ht
  have hw' := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ha)
  have hk' : (1 - (q : ℝ)^2 * t) * K ≤ K := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 - (q : ℝ)^2 * t ≤ 1 by linarith) hk
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith [hw'.trans hk']
  -- END PROOF

end LeanLibrary.DriftBarrier
