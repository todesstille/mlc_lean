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

theorem branch_correction {D : Angle × unitInterval → ℂ} (h : Continuous D)
    (hi : ∀ v, D (v,0) = 1) {u : Angle} (hn : ∀ t, D (u,t) ≠ 0)
    (hr : ∀ᶠ v in 𝓝 u, ∀ t, 0 < (D (v,t) / D (u,t)).re) :
    ∀ᶠ v in 𝓝 u, pathBranch (fun s => D (v,s)) 1 =
      pathBranch (fun s => D (u,s)) 1 + Complex.log (D (v,1)/D (u,1)) := by
  -- BEGIN PROOF
  have hc (v : Angle) : Continuous (fun s : unitInterval => D (v,s)) :=
    h.comp (continuous_const.prodMk continuous_id)
  have hu := path_branch_log (hc u) (hi u) hn
  filter_upwards [hr] with v hv
  exact (adjust_path hu (hc v) (hi v) hn hv).2
  -- END PROOF

end LeanLibrary.AngularLog
