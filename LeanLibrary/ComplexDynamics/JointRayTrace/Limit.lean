module

public import LeanLibrary.ComplexDynamics.JointRayTrace.Defs

public section

namespace LeanLibrary.JointRayTrace

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior

theorem value_at_edge {g : ℂ → ℂ} (hc : ContinuousOn (traceRay g) directionsCircle)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (1 : unitInterval),
      ∀ u : Angle, dist (radialValue g u s) (traceRay g u) < ε) (u : Angle) :
    Tendsto (fun w : Angle × unitInterval => radialValue g w.1 w.2)
      (𝓝 (u,1)) (𝓝 (traceRay g u)) := by
  -- BEGIN PROOF
  have htrace : Continuous (fun v : Angle => traceRay g v) := hc.domRestrict
  have hfst : Tendsto (Prod.fst : Angle × unitInterval → Angle) (𝓝 (u, 1)) (𝓝 u) :=
    continuous_fst.continuousAt
  have hsnd : Tendsto (Prod.snd : Angle × unitInterval → unitInterval)
      (𝓝 (u, 1)) (𝓝 1) := continuous_snd.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf := half_pos hε
  have htrace' := Metric.tendsto_nhds.mp ((htrace.tendsto u).comp hfst) (ε / 2) hhalf
  filter_upwards [hsnd.eventually (ht (ε / 2) hhalf), htrace'] with w hw hw'
  have he := dist_triangle (radialValue g w.1 w.2) (traceRay g w.1) (traceRay g u)
  change dist (traceRay g w.1) (traceRay g u) < ε / 2 at hw'
  exact he.trans_lt ((add_lt_add (hw w.1) hw').trans_eq (add_halves ε))
  -- END PROOF

end LeanLibrary.JointRayTrace
