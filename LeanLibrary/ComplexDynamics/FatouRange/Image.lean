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

theorem view_range {h Φ : ℂ → ℂ} {z : ℂ} {R : ℝ} (hc : CriticalCoordinate h Φ)
    (hm : MapsTo (stepChart h z) (ball 0 R) petal) :
    viewed h Φ z '' ball 0 R ⊆ Φ '' criticalRegion h := by
  -- BEGIN PROOF
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨stepChart h z u, hc.contains (hm hu), rfl⟩
  -- END PROOF

end LeanLibrary.FatouRange
