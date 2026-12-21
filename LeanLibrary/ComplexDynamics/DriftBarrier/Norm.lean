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

theorem decrease_norm {q : ℕ} {t : ℝ} {W V : ℂ} (hq : 0 < q) (ht : 0 < t)
    (ha : (q:ℝ)^2*t ≤ 1) (hb : t*‖W‖ ≤ 4)
    (he : ‖V - ((1-(q:ℂ)^2*(t:ℂ))*W - (q:ℂ))‖ ≤ 1/2) : t*‖V‖ < 4 := by
  -- BEGIN PROOF
  let a : ℝ := 1 - (q : ℝ)^2 * t
  let U : ℂ := (1 - (q : ℂ)^2 * (t : ℂ)) * W - (q : ℂ)
  have han : 0 ≤ a := sub_nonneg.mpr ha
  have haC : (a : ℂ) = 1 - (q : ℂ)^2 * (t : ℂ) := by
    dsimp [a]
    push_cast
    rfl
  have hU : ‖U‖ ≤ a * ‖W‖ + (q : ℝ) := by
    change ‖(1 - (q : ℂ)^2 * (t : ℂ)) * W - (q : ℂ)‖ ≤ _
    rw [← haC]
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_mul, Complex.norm_of_nonneg han, Complex.norm_natCast])
  have hV : ‖V‖ ≤ a * ‖W‖ + (q : ℝ) + 1 / 2 := by
    calc
      ‖V‖ = ‖U + (V - U)‖ := by rw [add_sub_cancel]
      _ ≤ ‖U‖ + ‖V - U‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hU he
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (q : ℝ) + 1 / 2 < 4 * (q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (le_trans zero_le_one hq1)]
  calc
    t * ‖V‖ ≤ t * (a * ‖W‖ + (q : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_left hV ht.le
    _ = a * (t * ‖W‖) + t * ((q : ℝ) + 1 / 2) := by ring
    _ ≤ a * 4 + t * ((q : ℝ) + 1 / 2) := by gcongr
    _ < a * 4 + t * (4 * (q : ℝ)^2) := by gcongr
    _ = 4 := by dsimp [a]; ring
  -- END PROOF

end LeanLibrary.DriftBarrier
