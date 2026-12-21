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

theorem continuous_edge {g : ℂ → ℂ} {u : Angle}
    (hl : Tendsto (fun w : Angle × unitInterval => radialValue g w.1 w.2)
      (𝓝 (u,1)) (𝓝 (traceRay g u)))
    (hp : ∀ w : Angle × unitInterval, 0 < w.2.val →
      closedFamily g w = radiusArg w.1 w.2 * radialValue g w.1 w.2) :
    ContinuousAt (closedFamily g) (u,1) := by
  -- BEGIN PROOF
  have ha : Continuous (fun w : Angle × unitInterval => radiusArg w.1 w.2) := by
    unfold radiusArg
    fun_prop
  have hs : Continuous (fun w : Angle × unitInterval => w.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hpos : 0 < (1 : unitInterval).val := by simp
  have he : ∀ᶠ w : Angle × unitInterval in 𝓝 (u, 1),
      radiusArg w.1 w.2 * radialValue g w.1 w.2 = closedFamily g w := by
    filter_upwards [(hs.tendsto (u, 1)).eventually (Ioi_mem_nhds hpos)] with w hw
    exact (hp w hw).symm
  have hlim := ((ha.tendsto (u, 1)).mul hl).congr' he
  have hval : closedFamily g (u, 1) = radiusArg u 1 * traceRay g u := by
    rw [hp (u, 1) hpos]
    simp [radialValue]
  rw [← hval] at hlim
  exact hlim
  -- END PROOF

end LeanLibrary.JointRayTrace
