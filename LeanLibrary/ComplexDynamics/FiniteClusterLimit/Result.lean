module

public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Near
public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Far
public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Intermediate
public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Sphere
public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Finite
public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Limit
public import LeanLibrary.ComplexDynamics.FiniteClusterLimit.Sample

public section
noncomputable section

namespace LeanLibrary.FiniteClusterLimit

open Complex Function Filter Metric Set Topology
open scoped Topology

variable {f : ℝ → ℂ} {K : Set ℂ}

theorem unique_endpoint (hc : ContinuousOn f (Ioi 0)) (hf : (endPoints f).Finite) :
    (endPoints f).Subsingleton := by
  intro x hx y hy
  exact arc_distance_zero hf (fun _ hl hr =>
    sphere_endpoint (arc_crosses hc (arc_inside hy hl) (arc_outside hx hr)))

theorem finite_end_lands (hc : ContinuousOn f (Ioi 0)) (hf : (endPoints f).Finite)
    (hk : IsCompact K) (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ K) :
    ∃ x ∈ endPoints f, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 x) :=
  converges_of_subsingleton hk hb (unique_endpoint hc hf)

end LeanLibrary.FiniteClusterLimit
