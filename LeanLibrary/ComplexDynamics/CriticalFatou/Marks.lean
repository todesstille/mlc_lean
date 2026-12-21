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

theorem coordinate_marks {h Φ : ℂ → ℂ} (hc : CriticalCoordinate h Φ) (n : ℕ) :
    post h n ∈ criticalRegion h ∧ Φ (post h n) = 1 + n := by
  -- BEGIN PROOF
  have hv := hc.contains (show criticalValue ∈ petal from value_height.ge)
  exact ⟨hc.abel.mapsTo.iterate n hv, (hc.abel.iterate_apply hv n).trans (by rw [hc.normalized])⟩
  -- END PROOF

end LeanLibrary.CriticalFatou
