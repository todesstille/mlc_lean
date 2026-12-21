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

theorem petal_as_image : petal = (fun w : ℂ => -2 * w⁻¹) '' {w : ℂ | 27/2 ≤ w.re} := by
  -- BEGIN PROOF
  ext z
  constructor
  · intro hz
    refine ⟨(-z/2)⁻¹, hz, ?_⟩
    change -2 * ((-z/2)⁻¹)⁻¹ = z
    rw [inv_inv]
    ring
  · rintro ⟨w, hw, rfl⟩
    change 27/2 ≤ ((-(-2 * w⁻¹)/2)⁻¹).re
    have he : -(-2 * w⁻¹)/2 = w⁻¹ := by ring
    rwa [he, inv_inv]
  -- END PROOF

end LeanLibrary.CriticalFatou
