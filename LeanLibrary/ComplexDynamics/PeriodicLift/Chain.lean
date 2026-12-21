module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Defs

public section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem germ_chain_rule {A B p : ℂ → ℂ} {a : ℂ}
    (ha : AnalyticAt ℂ A a) (hb : AnalyticAt ℂ B (p a))
    (hp : AnalyticAt ℂ p a) (hf : A a = a)
    (hg : ∀ᶠ z in 𝓝 a, B (p z) = p (A z)) :
    deriv B (p a) * deriv p a = deriv p a * deriv A a := by
  -- BEGIN PROOF
  have hp' : HasDerivAt p (deriv p a) (A a) := by
    rw [hf]
    exact hp.differentiableAt.hasDerivAt
  have hl := hb.differentiableAt.hasDerivAt.comp a hp.differentiableAt.hasDerivAt
  have hr := hp'.comp a ha.differentiableAt.hasDerivAt
  have he : B ∘ p =ᶠ[𝓝 a] p ∘ A := hg
  exact (hl.congr_of_eventuallyEq he.symm).unique hr
  -- END PROOF

end LeanLibrary.PeriodicLift
