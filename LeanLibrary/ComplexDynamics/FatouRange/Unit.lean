module

public import LeanLibrary.ComplexDynamics.FatouRange.Defs

public section

namespace LeanLibrary.FatouRange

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
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

theorem view_unit {h Φ : ℂ → ℂ} {z : ℂ} (hc : CriticalCoordinate h Φ) (hz : z ∈ petal) :
    viewed h Φ z 0 = Φ z ∧ viewed h Φ z 1 = Φ z + 1 := by
  -- BEGIN PROOF
  have hstep : stepChart h z 1 = h z := by
    simp only [stepChart, stepVec, mul_one]
    abel
  refine ⟨by simp [viewed, stepChart], ?_⟩
  rw [viewed, Function.comp_apply, hstep]
  exact hc.abel.map_apply (hc.contains hz)
  -- END PROOF

end LeanLibrary.FatouRange
