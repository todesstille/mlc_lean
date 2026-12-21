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

theorem funnel_cycle {h : ℂ → ℂ} (hs : petal ⊆ funnel h) (hh : high ⊆ petal) :
    MapsTo h (funnel h) petal ∧ MapsTo h (funnel h) (funnel h) ∧ MapsTo h petal petal := by
  -- BEGIN PROOF
  have hp : MapsTo h (funnel h) petal := fun _ hz => hh hz.2
  exact ⟨hp, fun _ hz => hs (hp hz), fun _ hz => hp (hs hz)⟩
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
