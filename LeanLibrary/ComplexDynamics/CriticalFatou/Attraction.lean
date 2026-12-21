module

public import LeanLibrary.ComplexDynamics.CriticalFatou.Defs

public section

namespace LeanLibrary.CriticalFatou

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
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation

theorem converges_on_petal {h : ℂ → ℂ} {z : ℂ}
    (hn : ∀ n : ℕ, h^[n] z ≠ 0 ∧ ‖h^[n] z‖ ≤ rate n) : Escapes h z := by
  -- BEGIN PROOF
  exact ⟨fun n ↦ (hn n).1, squeeze_zero_norm (fun n ↦ (hn n).2) rate_limit⟩
  -- END PROOF

end LeanLibrary.CriticalFatou
