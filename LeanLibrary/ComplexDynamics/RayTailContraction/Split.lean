module

public import LeanLibrary.ComplexDynamics.RayTailContraction.Defs

public section

namespace LeanLibrary.RayTailContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand

theorem tail_split {n : ℕ} {D t s T : ℝ} (hd : 1 < D) (ht : 0 < t) (hs : s < T)
    (hl : D*t < s) (hh : s ≤ D^(n+1)*t) :
    t ≤ s/D ∧ s/D ≤ s ∧ s/D ≤ D^n*t ∧ s ≤ D^n*(D*t) ∧ D*(s/D) = s := by
  -- BEGIN PROOF
  have hd0 : 0 < D := zero_lt_one.trans hd
  have hs0 : 0 < s := (mul_pos hd0 ht).trans hl
  have hupper : s ≤ D^n * (D*t) := by
    simpa only [pow_succ, mul_assoc] using hh
  refine ⟨(le_div_iff₀ hd0).mpr (by simpa only [mul_comm t D] using hl.le),
    div_le_self hs0.le hd.le, ?_, hupper, mul_div_cancel₀ s hd0.ne'⟩
  apply (div_le_iff₀ hd0).mpr
  calc
    s ≤ D^n * (D*t) := hupper
    _ = D^n * t * D := by ring
  -- END PROOF

end LeanLibrary.RayTailContraction
