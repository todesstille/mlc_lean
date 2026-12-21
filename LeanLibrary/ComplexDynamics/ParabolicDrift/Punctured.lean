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

theorem scale_difference {f h v : ℂ → ℂ} {a : ℂ} {ν : ℕ} (hn : 0 < ν) (ha : h a ≠ 0)
    (he : (fun z => f z - z) =ᶠ[𝓝 a] fun z => (z-a)^(ν+1) * h z)
    (hv : v = petalFactor a ν h) (hl : Tendsto v (𝓝 a) (𝓝 1))
    (hf : ∀ z w b : ℂ, w-z = (z-a)^(ν+1)*b → w-a = (z-a)*(1+(z-a)^ν*b))
    (hs : ∀ z w b u : ℂ, z ≠ a → u ≠ 0 → w-a = (z-a)*u → u-1 = (z-a)^ν*b →
      petalScale a (h a) ν w - petalScale a (h a) ν z = petalStep ν (h a) u b) :
    ∀ᶠ z in 𝓝[≠] a, f z ≠ a ∧ petalScale a (h a) ν (f z) - petalScale a (h a) ν z =
      petalStep ν (h a) (v z) (h z) := by
  -- BEGIN PROOF
  have hne : ∀ᶠ z in 𝓝 a, v z ≠ 0 := hl.eventually (eventually_ne_nhds one_ne_zero)
  have hpunctured : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  filter_upwards [hpunctured, he.filter_mono nhdsWithin_le_nhds,
    hne.filter_mono nhdsWithin_le_nhds] with z hza hez hvz
  have hprod : f z - a = (z - a) * v z := by
    rw [hv, petalFactor]
    exact hf z (f z) (h z) hez
  have hstep : v z - 1 = (z-a)^ν * h z := by
    rw [hv, petalFactor]
    ring
  refine ⟨sub_ne_zero.mp ?_, hs z (f z) (h z) (v z) hza hvz hprod hstep⟩
  rw [hprod]
  exact mul_ne_zero (sub_ne_zero.mpr hza) hvz
  -- END PROOF

end LeanLibrary.ParabolicDrift
