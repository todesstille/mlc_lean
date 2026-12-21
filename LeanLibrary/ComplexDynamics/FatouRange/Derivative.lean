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

theorem view_derivative {h Φ : ℂ → ℂ} {z : ℂ} (hc : CriticalCoordinate h Φ) (hz : z ∈ petal) :
    deriv (viewed h Φ z) 0 = speed h Φ z := by
  -- BEGIN PROOF
  have hd : HasDerivAt (fun u : ℂ => stepVec h z * u) (stepVec h z) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (stepVec h z)
  have hc' : HasDerivAt (stepChart h z) (stepVec h z) 0 := hd.const_add z
  have he : stepChart h z 0 = z := by simp [stepChart]
  have ha := (hc.abel.analyticOnNhd z (hc.contains hz)).differentiableAt.hasDerivAt
  have hg : HasDerivAt Φ (deriv Φ z) (stepChart h z 0) := by rwa [he]
  exact (hg.comp 0 hc').deriv
  -- END PROOF

end LeanLibrary.FatouRange
