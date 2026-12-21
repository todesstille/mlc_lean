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

theorem zero_on_boundary {h Φ : ℂ → ℂ} (hc : CriticalCoordinate h Φ) :
    (0 : ℂ) ∈ frontier (criticalRegion h) := by
  -- BEGIN PROOF
  have hv : criticalValue ∈ criticalRegion h := hc.contains (show criticalValue ∈ petal from value_height.ge)
  have he := hc.limit criticalValue hv
  refine ⟨mem_closure_of_tendsto he.2 (Eventually.of_forall fun n => hc.abel.mapsTo.iterate n hv), ?_⟩
  intro hi
  have hn := (hc.limit 0 (interior_subset hi)).1 0
  exact hn (Function.iterate_zero_apply _ _)
  -- END PROOF

end LeanLibrary.CriticalFatou
