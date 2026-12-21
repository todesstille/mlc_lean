module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Defs

public section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem transfer_simple {h φ : ℂ → ℂ} (ha : AnalyticAt ℂ φ sourcePoint) (hb : AnalyticAt ℂ h (φ sourcePoint))
    (hd : deriv h (φ sourcePoint) = 0) (he : h ∘ φ =ᶠ[𝓝 sourcePoint] model)
    (hm : iteratedDeriv 2 model sourcePoint = 2) :
    deriv (deriv h) (criticalPoint φ) ≠ 0 := by
  -- BEGIN PROOF
  have hchain := iteratedDeriv_comp_two (hb.contDiffAt : ContDiffAt ℂ 2 h (φ sourcePoint))
    (ha.contDiffAt : ContDiffAt ℂ 2 φ sourcePoint)
  rw [(he.iteratedDeriv_eq 2).trans hm, hd, zero_mul, add_zero,
    iteratedDeriv_succ, iteratedDeriv_one] at hchain
  intro hzero
  change deriv (deriv h) (φ sourcePoint) = 0 at hzero
  rw [hzero, zero_mul] at hchain
  exact two_ne_zero hchain
  -- END PROOF

end LeanLibrary.InouShishikuraDomain
