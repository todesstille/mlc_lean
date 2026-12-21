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

theorem view_analytic {h Φ : ℂ → ℂ} {z : ℂ} {R : ℝ} (hc : CriticalCoordinate h Φ)
    (hm : MapsTo (stepChart h z) (ball 0 R) petal) :
    AnalyticOnNhd ℂ (viewed h Φ z) (ball 0 R) := by
  -- BEGIN PROOF
  have ha (u : ℂ) : AnalyticAt ℂ (stepChart h z) u := by
    unfold stepChart
    fun_prop
  exact hc.abel.analyticOnNhd.comp (fun u _ ↦ ha u) (fun _ hu ↦ hc.contains (hm hu))
  -- END PROOF

end LeanLibrary.FatouRange
