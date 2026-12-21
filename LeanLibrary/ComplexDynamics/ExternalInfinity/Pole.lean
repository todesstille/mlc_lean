module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem pole_at_zero {g : ℂ → ℂ} (hc : ContinuousAt g 0) (hn : g 0 = 1) : tendsLarge g := by
  -- BEGIN PROOF
  intro M
  have hp : ContinuousAt (fun z : ℂ ↦ M * ‖z‖) 0 := by fun_prop
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0, M * ‖z‖ < 1 / 2 :=
    hp.eventually_lt continuousAt_const (by simp)
  have hlarge : ∀ᶠ z : ℂ in 𝓝 0, 1 / 2 < ‖g z‖ :=
    continuousAt_const.eventually_lt hc.norm (by norm_num [hn])
  filter_upwards [hsmall, hlarge] with z hs hl hz
  rw [externalPoint, norm_div]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hz)).mpr (hs.trans hl)
  -- END PROOF

end LeanLibrary.ExternalInfinity
