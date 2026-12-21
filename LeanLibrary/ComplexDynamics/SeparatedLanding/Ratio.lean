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

theorem band_ratio {g : ℂ → ℂ} {U : Set ℂ} {D ε t s : ℝ} (ht : 0 < t)
    (hl : t ≤ s) (hh : s ≤ D*t) (h : goodBand g U D ε t)
    {u : ℂ} (hu : ‖u‖ = 1) :
    dist (dynRay g u t) (dynRay g u s) ≤ ε := by
  -- BEGIN PROOF
  have hv : s / t ∈ Icc (1 : ℝ) D :=
    ⟨(le_div_iff₀ ht).mpr (by simpa only [one_mul] using hl), (div_le_iff₀ ht).mpr hh⟩
  have he := (h u hu (s / t) hv).2
  rw [div_mul_cancel₀ _ ht.ne'] at he
  exact he.le
  -- END PROOF

end LeanLibrary.SeparatedLanding
