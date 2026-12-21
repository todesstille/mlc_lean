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

theorem region_properties {h : ℂ → ℂ} (hh : h ∈ baseClass) (hp : IsPreconnected petal) :
    IsOpen (criticalRegion h) ∧ IsConnected (criticalRegion h) ∧
    petal ⊆ criticalRegion h ∧ criticalRegion h ⊆ funnel h := by
  -- BEGIN PROOF
  have h := neighborhood hh
  exact ⟨h.1.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr h.2.1,
    hp.subset_connectedComponentIn (show criticalValue ∈ petal from value_height.ge) (captured hh),
    connectedComponentIn_subset _ _⟩
  -- END PROOF

end LeanLibrary.CriticalFatou
