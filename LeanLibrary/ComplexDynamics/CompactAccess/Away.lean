module

public import LeanLibrary.ComplexDynamics.CompactAccess.Defs

public section

namespace LeanLibrary.CompactAccess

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
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open LeanLibrary.BoundaryParametrization
open LeanLibrary.ExternalEscape LeanLibrary.FixedRayCycle

theorem antipodal_gap {S : Set ℂ} (hk : IsCompact S) (hn : ∀ u ∈ S, ∀ v ∈ S, u ≠ -v) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ S, ∀ v ∈ S, r ≤ ‖u+v‖ := by
  -- BEGIN PROOF
  by_cases hS : S.Nonempty
  · have hc : Continuous (fun p : ℂ × ℂ => ‖p.1 + p.2‖) := by fun_prop
    obtain ⟨p, hp, hmin⟩ := (hk.prod hk).exists_isMinOn (hS.prod hS) hc.continuousOn
    have hpos : 0 < ‖p.1 + p.2‖ :=
      norm_pos_iff.mpr (fun he => hn p.1 hp.1 p.2 hp.2 (eq_neg_iff_add_eq_zero.mpr he))
    exact ⟨_, hpos, fun u hu v hv => isMinOn_iff.mp hmin (u, v) ⟨hu, hv⟩⟩
  · exact ⟨1, zero_lt_one, fun u hu _ _ => (hS ⟨u, hu⟩).elim⟩
  -- END PROOF

end LeanLibrary.CompactAccess
