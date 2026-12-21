module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Defs

public section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

theorem high_open {A a : ℂ} {ν : ℕ} (hn : 0 < ν) (ha : A ≠ 0) {T : ℝ} (ht : 0 < T) :
    IsOpen (highPetal (petalScale a A ν) T) := by
  -- BEGIN PROOF
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hz' : T < (petalScale a A ν z).re := hz
  have hza : z ≠ a := by
    intro he
    subst z
    simp [petalScale, zero_pow hn.ne'] at hz'
    exact (lt_asymm ht hz')
  have hden : -(ν : ℂ) * A * (z - a)^ν ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) ha)
      (pow_ne_zero _ (sub_ne_zero.mpr hza))
  have hc : Continuous (fun w : ℂ => -(ν : ℂ) * A * (w - a)^ν) := by fun_prop
  have hs : ContinuousAt (petalScale a A ν) z := hc.continuousAt.inv₀ hden
  have hre : ContinuousAt (fun w => (petalScale a A ν w).re) z :=
    Complex.continuous_re.continuousAt.comp hs
  exact hre.eventually (lt_mem_nhds hz')
  -- END PROOF

end LeanLibrary.ParabolicIsolation
