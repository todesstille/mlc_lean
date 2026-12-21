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

theorem continuous_radial {g : ℂ → ℂ} {c : ℂ} (h : ContinuousLanding c g)
    {w : Angle × unitInterval} (hw : w.2 ≠ 1) : ContinuousAt (closedFamily g) w := by
  -- BEGIN PROOF
  have hu : ‖(w.1 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp w.1.property
  have hr := radius_inside hw (radius_norm hu w.2)
  have hc : Continuous (fun q : Angle × unitInterval => radiusArg q.1 q.2) := by
    unfold radiusArg
    fun_prop
  have hs : Tendsto (Prod.snd : Angle × unitInterval → unitInterval) (𝓝 w) (𝓝 w.2) :=
    continuous_snd.continuousAt
  apply ((h.chart.analytic _ hr).continuousAt.comp_of_eq (hc.continuousAt (x := w)) rfl).congr
  filter_upwards [hs.eventually (eventually_ne_nhds hw)] with q hq
  change g (radiusArg q.1 q.2) = closedFamily g q
  rw [closedFamily, closedNumerator, Function.update_of_ne hq]
  -- END PROOF

end LeanLibrary.JointRayTrace
