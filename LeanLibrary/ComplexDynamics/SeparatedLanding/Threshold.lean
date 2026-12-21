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

theorem band_threshold {g : ℂ → ℂ} {U : Set ℂ} {D ε : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), goodBand g U D ε t) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t < T → goodBand g U D ε t := by
  -- BEGIN PROOF
  obtain ⟨T, hT, hh⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
  exact ⟨T, hT, fun t ht htT => hh (show t ∈ Ioo (0 : ℝ) T from ⟨ht, htT⟩)⟩
  -- END PROOF

end LeanLibrary.SeparatedLanding
