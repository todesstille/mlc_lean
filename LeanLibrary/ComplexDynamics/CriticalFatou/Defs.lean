module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Result
public import LeanLibrary.ComplexDynamics.AbelContinuation.Result
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
noncomputable section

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

def criticalRegion (h : ℂ → ℂ) := connectedComponentIn (funnel h) criticalValue

structure CriticalCoordinate (h Φ : ℂ → ℂ) : Prop where
  connected : IsConnected (criticalRegion h)
  contains : petal ⊆ criticalRegion h
  abel : IsAbelFatouCoordOn h Φ (criticalRegion h)
  normalized : Φ criticalValue = 1
  limit : ∀ z ∈ criticalRegion h, Escapes h z

end LeanLibrary.CriticalFatou
