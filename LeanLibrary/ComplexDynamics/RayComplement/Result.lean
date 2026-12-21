module

public import LeanLibrary.ComplexDynamics.RayComplement.Continuous
public import LeanLibrary.ComplexDynamics.RayComplement.Lift
public import LeanLibrary.ComplexDynamics.RayComplement.Positive
public import LeanLibrary.ComplexDynamics.RayComplement.Adjust
public import LeanLibrary.ComplexDynamics.RayComplement.Endpoint
public import LeanLibrary.ComplexDynamics.RayComplement.Cancel

public section
noncomputable section

namespace LeanLibrary.RayComplement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

variable {g : ℂ → ℂ} {c u v x y : ℂ}

theorem log_off (h : RayEnd c g u x) (hy : y ∈ offRay g u x) :
    PathLog (rayDifference g u x y) (rayLog g u x y) :=
  path_branch_log (difference_path h y).1 (difference_path h y).2 hy

theorem local_correction (h : RayEnd c g u x) (hy : y ∈ offRay g u x) :
    ∀ᶠ z in 𝓝 y, z ∈ offRay g u x ∧
      rayLog g u x z 1 = rayLog g u x y 1 + Complex.log ((x-z)/(x-y)) := by
  filter_upwards [ratio_nearby h hy (difference_path h y).1] with z hz
  obtain ⟨hc,ha⟩ := difference_path h z
  obtain ⟨hn,he⟩ := adjust_path (log_off h hy) hc ha hy hz
  rw [(off_endpoint h hy z).2] at he
  exact ⟨hn,he⟩

theorem local_separation (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hy : y ∈ offPair g u v x) :
    ∀ᶠ z in 𝓝 y, z ∈ offPair g u v x ∧ separation g u v x z = separation g u v x y := by
  filter_upwards [local_correction h hy.1,local_correction k hy.2] with z ha hb
  exact ⟨⟨ha.1,hb.1⟩,cancel_correction ha.2 hb.2⟩

end LeanLibrary.RayComplement
