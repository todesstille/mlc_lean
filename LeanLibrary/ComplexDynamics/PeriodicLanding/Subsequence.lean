module

public import LeanLibrary.ComplexDynamics.PeriodicLanding.Defs

public section

namespace LeanLibrary.PeriodicLanding

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk
open LeanLibrary.RayOmission
open LeanLibrary.RayReturn
open LeanLibrary.MultiplierComparison

theorem even_power_limit {b : ℂ} (hb : ‖b‖ = 1) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ x : ℂ,
      Tendsto (fun n => b^(2*s n)) atTop (𝓝 x) := by
  -- BEGIN PROOF
  have hs : ∀ n : ℕ, b ^ (2 * n) ∈ sphere (0 : ℂ) 1 := by
    intro n
    rw [mem_sphere, dist_zero_right, norm_pow, hb, one_pow]
  obtain ⟨x, _, s, hmono, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hs
  exact ⟨s, hmono, x, hlim⟩
  -- END PROOF

end LeanLibrary.PeriodicLanding
