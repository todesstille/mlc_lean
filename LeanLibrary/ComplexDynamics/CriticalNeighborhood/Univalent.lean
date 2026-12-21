module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Defs

public section

namespace LeanLibrary.CriticalNeighborhood

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains

theorem larger_injective {h φ : ℂ → ℂ}
    (hp : ∀ w ∈ ball (0 : ℂ) (3/20), ∃ z ∈ ball (0 : ℂ) (1/3), φ z = w ∧ h w = model z) :
    InjOn h (ball 0 (3/20)) := by
  -- BEGIN PROOF
  intro v hv w hw he
  obtain ⟨x, hx, hvx, hmx⟩ := hp v hv
  obtain ⟨y, hy, hwy, hmy⟩ := hp w hw
  have hxy := cubic_injective hx hy (hmx.symm.trans (he.trans hmy))
  exact hvx.symm.trans ((congrArg φ hxy).trans hwy)
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
