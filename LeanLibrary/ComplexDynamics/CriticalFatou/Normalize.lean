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

theorem normalize_at_value {h Φ : ℂ → ℂ} (ha : IsAbelFatouCoordOn h Φ (criticalRegion h)) :
    ∃ Ψ, IsAbelFatouCoordOn h Ψ (criticalRegion h) ∧ Ψ criticalValue = 1 := by
  -- BEGIN PROOF
  exact ⟨_, abel_translate ha (1 - Φ criticalValue), by ring⟩
  -- END PROOF

end LeanLibrary.CriticalFatou
