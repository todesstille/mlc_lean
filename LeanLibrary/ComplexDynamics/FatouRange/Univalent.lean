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

theorem view_injective {h Φ : ℂ → ℂ} {z : ℂ} {R : ℝ} (hc : CriticalCoordinate h Φ)
    (hs : stepVec h z ≠ 0) (hm : MapsTo (stepChart h z) (ball 0 R) petal) :
    InjOn (viewed h Φ z) (ball 0 R) := by
  -- BEGIN PROOF
  intro u hu v hv he
  have hh := hc.abel.injOn (hc.contains (hm hu)) (hc.contains (hm hv)) he
  change z + stepVec h z * u = z + stepVec h z * v at hh
  exact mul_left_cancel₀ hs (add_left_cancel hh)
  -- END PROOF

end LeanLibrary.FatouRange
