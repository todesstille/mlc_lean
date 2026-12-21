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

theorem fixed_modulus {q : ℕ} {t : ℝ} {W : ℂ} (h : Drifts q t W W) (ht : 0 ≤ t) :
    (q:ℝ)^2*(t*‖W‖) ≤ q + (1+t*‖W‖)/16 := by
  -- BEGIN PROOF
  unfold Drifts at h
  have he : W - ((1 - (q : ℂ)^2 * (t : ℂ)) * W - q) =
      (q : ℂ)^2 * (t : ℂ) * W + q := by ring
  rw [he, mul_assoc ((q : ℂ)^2) (t : ℂ) W] at h
  have hb := norm_sub_le ((q : ℂ)^2 * (t : ℂ) * W + q) (q : ℂ)
  simp only [add_sub_cancel_right, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_of_nonneg ht, mul_assoc] at hb
  exact hb.trans (by linarith)
  -- END PROOF

end LeanLibrary.DriftBarrier
