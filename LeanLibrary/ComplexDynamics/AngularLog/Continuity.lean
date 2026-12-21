module

public import LeanLibrary.ComplexDynamics.AngularLog.Defs

public section

namespace LeanLibrary.AngularLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation

theorem correction_continuous {u : Angle} {D : Angle × unitInterval → ℂ} {F : Angle → ℂ}
    (h : Continuous D) (hn : D (u,1) ≠ 0)
    (he : ∀ᶠ v in 𝓝 u, F v = F u + Complex.log (D (v,1)/D (u,1))) :
    ContinuousAt F u := by
  -- BEGIN PROOF
  have hc : Continuous (fun v : Angle => D (v, 1) / D (u, 1)) :=
    (h.comp' (continuous_id.prodMk continuous_const)).div_const _
  have hs : D (u, 1) / D (u, 1) ∈ Complex.slitPlane := by
    rw [div_self hn]
    exact Complex.one_mem_slitPlane
  apply (continuousAt_const.add (hc.continuousAt.clog hs)).congr
  exact he.mono fun v hv => hv.symm
  -- END PROOF

end LeanLibrary.AngularLog
