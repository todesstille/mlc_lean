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

theorem petal_iterated {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : z ∈ petal) (n : ℕ) :
    h^[n] z ≠ 0 ∧ ‖h^[n] z‖ ≤ rate n := by
  -- BEGIN PROOF
  have hi := height_iterate hz (funnel_cycle (captured hh) high_open.2).2.2
    (fun _ hw => base_advance hh hw) n
  have hh' : 27/2 ≤ height z := hz
  exact ⟨(petal_bound hi.1).1, height_to_rate (by linarith [hi.2])⟩
  -- END PROOF

end LeanLibrary.CriticalFatou
