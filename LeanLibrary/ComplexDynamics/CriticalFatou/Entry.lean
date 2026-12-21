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

theorem escape_preimage {h : ℂ → ℂ} {z : ℂ} (h0 : h 0 = 0) (ht : Escapes h (h z)) :
    Escapes h z := by
  -- BEGIN PROOF
  refine ⟨?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      intro he
      have hz : z = 0 := he
      exact ht.1 0 (by simpa only [iterate_zero_apply, hz] using h0)
    | succ n =>
      rw [Function.iterate_succ_apply]
      exact ht.1 n
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Function.iterate_succ_apply] using ht.2
  -- END PROOF

end LeanLibrary.CriticalFatou
