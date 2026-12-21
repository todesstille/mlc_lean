module

public import LeanLibrary.ComplexDynamics.RayTailContraction.Defs

public section

namespace LeanLibrary.RayTailContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand

theorem tail_reach {g : ℂ → ℂ} {T D ε : ℝ} (hd : 1 < D) (h : ∀ n : ℕ, tailBound g T D ε n) :
    smallTail g T ε := by
  -- BEGIN PROOF
  intro u hu t s ht hts hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / t) hd
  exact h n u hu t s ht hts hs ((div_lt_iff₀ ht).mp hn).le
  -- END PROOF

end LeanLibrary.RayTailContraction
