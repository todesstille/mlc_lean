module

public import LeanLibrary.ComplexDynamics.JointRayTrace.Defs

public section

namespace LeanLibrary.JointRayTrace

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior

theorem tail_in_radius {g : ℂ → ℂ} (ht : uniformTails g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 (1 : unitInterval), ∀ u : Angle, dist (radialValue g u s) (traceRay g u) < ε := by
  -- BEGIN PROOF
  obtain ⟨T, hT, hbound⟩ := trace_uniform ht (half_pos he)
  have ht' : ∀ᶠ s in 𝓝[≠] (1 : unitInterval), -Real.log s.val ∈ Ioo (0 : ℝ) T :=
    radial_time_limit.eventually (Ioo_mem_nhdsGT hT)
  filter_upwards [eventually_nhdsWithin_iff.mp ht'] with s hs u
  by_cases h : s = 1
  · simp [radialValue, h, he]
  · have hs' := hs (show s ∈ ({1} : Set unitInterval)ᶜ from h)
    have hu := (circle_properties.2 (u : ℂ)).mp u.property
    rw [radialValue, ite_eq_right h, dist_comm]
    exact (hbound u hu _ hs'.1 hs'.2).trans_lt (half_lt_self he)
  -- END PROOF

end LeanLibrary.JointRayTrace
