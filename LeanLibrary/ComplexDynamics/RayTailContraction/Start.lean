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

theorem tail_zero (g : ℂ → ℂ) (T D : ℝ) {ε : ℝ} (he : 0 < ε) : tailBound g T D ε 0 := by
  -- BEGIN PROOF
  intro u _ t s _ hts _ hs
  rw [pow_zero, one_mul] at hs
  rw [le_antisymm hs hts, dist_self]
  exact he.le
  -- END PROOF

end LeanLibrary.RayTailContraction
