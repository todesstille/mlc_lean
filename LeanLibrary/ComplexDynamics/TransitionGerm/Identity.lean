module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem germ_identity {g h : ℂ → ℂ} {y : ℂ} (hg : AnalyticAt ℂ g y) (hh : AnalyticAt ℂ h y)
    (he : ∃ᶠ z in 𝓝[≠] y, g z = h z) : ∀ᶠ z in 𝓝 y, g z = h z := by
  -- BEGIN PROOF
  exact (hg.frequently_eq_iff_eventually_eq hh).mp he
  -- END PROOF

end LeanLibrary.TransitionGerm
