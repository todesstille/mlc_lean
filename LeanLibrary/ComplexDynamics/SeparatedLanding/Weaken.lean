module

public import LeanLibrary.ComplexDynamics.SeparatedLanding.Defs

public section

namespace LeanLibrary.SeparatedLanding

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
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.ExternalEscape

theorem tail_mono {g : ℂ → ℂ} {T ε δ : ℝ} (h : smallTail g T δ) (hd : δ ≤ ε) : smallTail g T ε := by
  -- BEGIN PROOF
  intro u hu t s ht hts hs
  exact (h u hu t s ht hts hs).trans hd
  -- END PROOF

end LeanLibrary.SeparatedLanding
