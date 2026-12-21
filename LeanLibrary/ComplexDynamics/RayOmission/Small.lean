module

public import LeanLibrary.ComplexDynamics.RayOmission.Defs

public section

namespace LeanLibrary.RayOmission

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

theorem small_depth {D : ℝ} (hd : 2 ≤ D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t*(2*D) < 1 := by
  -- BEGIN PROOF
  have hD : 0 < 2 * D := mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans_le hd)
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨1 / (2 * D), div_pos one_pos hD, ?_⟩
  intro t ht
  exact ⟨ht.1, (lt_div_iff₀ hD).mp ht.2⟩
  -- END PROOF

end LeanLibrary.RayOmission
