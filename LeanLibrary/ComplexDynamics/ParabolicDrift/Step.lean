module

public import LeanLibrary.ComplexDynamics.ParabolicDrift.Defs

public section

namespace LeanLibrary.ParabolicDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure

theorem scale_step {z a w A b v : ℂ} {ν : ℕ} (hn : 0 < ν) (ha : A ≠ 0)
    (hz : z ≠ a) (hv : v ≠ 0) (hf : w-a = (z-a)*v) (hb : v-1 = (z-a)^ν*b) :
    petalScale a A ν w - petalScale a A ν z = petalStep ν A v b := by
  -- BEGIN PROOF
  have hn' : (ν : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' := sub_ne_zero.mpr hz
  have he := geom_sum_mul v ν
  rw [hb] at he
  calc
    petalScale a A ν w - petalScale a A ν z =
        (v ^ ν - 1) / ((ν : ℂ) * A * (z - a) ^ ν * v ^ ν) := by
      rw [petalScale, petalScale, hf, mul_pow]
      field_simp [hn', ha, hz', hv]
      ring
    _ = petalStep ν A v b := by
      rw [← he, petalStep]
      field_simp [hn', ha, hz', hv]
  -- END PROOF

end LeanLibrary.ParabolicDrift
