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

theorem region_absorbed {h : ℂ → ℂ} (hh : h ∈ baseClass)
    (ho : IsOpen (criticalRegion h)) (hs : petal ⊆ criticalRegion h)
    (hf : criticalRegion h ⊆ funnel h)
    (ht : ∀ z ∈ criticalRegion h, Escapes h z) (R : ℝ) :
    Absorbed h (criticalRegion h) (attracting h R) := by
  -- BEGIN PROOF
  have hb := neighborhood hh
  exact ⟨ho, hb.2.2.2.1.mono hf, hb.2.2.1.mono hf,
    fun _ hz => hs (high_open.2 (hf hz).2),
    fun z hz => (enters hh (ht z hz) R).exists⟩
  -- END PROOF

end LeanLibrary.CriticalFatou
