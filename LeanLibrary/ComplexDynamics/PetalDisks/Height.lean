module

public import LeanLibrary.ComplexDynamics.PetalDisks.Defs

public section

namespace LeanLibrary.PetalDisks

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
open LeanLibrary.CriticalFatou

theorem orbit_height {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : z ∈ petal) (n : ℕ) :
    h^[n] z ∈ petal ∧ 27/2 + n ≤ height (h^[n] z) := by
  -- BEGIN PROOF
  have hi := (funnel_cycle (captured hh) high_open.2).2.2
  obtain ⟨hp, hb⟩ := height_iterate hz hi (fun _ hu ↦ base_advance hh hu) n
  have hz' : (27 : ℝ) / 2 ≤ height z := hz
  exact ⟨hp, (add_le_add hz' le_rfl).trans hb⟩
  -- END PROOF

end LeanLibrary.PetalDisks
