module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem inverse_derivative {c l : ℂ} {F m : ℂ → ℂ} (hf : AnalyticAt ℂ F l)
    (hm : AnalyticAt ℂ m 0) (h0 : m 0 = l)
    (he : ∀ᶠ t in 𝓝 (0 : ℂ), F (m t) = c + t) :
    deriv F l * deriv m 0 = 1 := by
  -- BEGIN PROOF
  have hF : HasDerivAt F (deriv F l) (m 0) := h0.symm ▸ hf.differentiableAt.hasDerivAt
  have hcomp := hF.comp 0 hm.differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun t : ℂ => c + t) 1 0 := (hasDerivAt_id' 0).const_add c
  have heq : F ∘ m =ᶠ[𝓝 (0 : ℂ)] (fun t => c + t) := he
  exact (hcomp.congr_of_eventuallyEq heq.symm).unique hsum
  -- END PROOF

end LeanLibrary.SatelliteTangency
