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

theorem step_limit {v h : ℂ → ℂ} {a : ℂ} {ν : ℕ} (hn : 0 < ν) (hh : ContinuousAt h a)
    (ha : h a ≠ 0) (hv : ContinuousAt v a) (he : v a = 1) :
    Tendsto (fun z => petalStep ν (h a) (v z) (h z)) (𝓝 a) (𝓝 1) := by
  -- BEGIN PROOF
  have hn₀ : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ContinuousAt (fun z => ∑ i ∈ Finset.range ν, (v z)^i) a :=
    (continuous_finsetSum (Finset.range ν) (fun i _ => continuous_pow i)).continuousAt.comp hv
  have hden : (ν : ℂ) * h a * (v a)^ν ≠ 0 := by
    rw [he, one_pow, mul_one]
    exact mul_ne_zero hn₀ ha
  have hc : ContinuousAt (fun z => petalStep ν (h a) (v z) (h z)) a :=
    (hh.mul hsum).div (continuousAt_const.mul (hv.pow ν)) hden
  have hval : petalStep ν (h a) (v a) (h a) = 1 := by
    simp only [petalStep, he, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
    rw [mul_comm (h a), div_self (mul_ne_zero hn₀ ha)]
  exact hval ▸ hc.tendsto
  -- END PROOF

end LeanLibrary.ParabolicDrift
