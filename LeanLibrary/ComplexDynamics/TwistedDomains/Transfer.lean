module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Defs

public section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem inject_base {h φ : ℂ → ℂ} (hi : InjOn model (ball (0 : ℂ) (1/3)))
    (hp : ∀ w ∈ ball (0 : ℂ) (4/27), ∃ z ∈ ball (0 : ℂ) (1/3), φ z = w ∧ h w = model z) :
    InjOn h (ball (0 : ℂ) (4/27)) := by
  -- BEGIN PROOF
  intro x hx y hy he
  obtain ⟨z, hz, hx', hzx⟩ := hp x hx
  obtain ⟨w, hw, hy', hwy⟩ := hp y hy
  have hzw := hi hz hw (hzx.symm.trans (he.trans hwy))
  exact hx'.symm.trans ((congrArg φ hzw).trans hy')
  -- END PROOF

end LeanLibrary.TwistedDomains
