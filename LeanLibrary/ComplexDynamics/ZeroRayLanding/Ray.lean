module

public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Defs

public section

namespace LeanLibrary.ZeroRayLanding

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.RayQuadrant
open LeanLibrary.PeriodicLanding
open LeanLibrary.RayReturn

theorem strict_ray {g : ℂ → ℂ} (h : ∀ s ∈ Ioo (0 : ℝ) 1, fourth (g s))
    {t : ℝ} (ht : 0 < t) : fourth (dynRay g 1 t) := by
  -- BEGIN PROOF
  have hp := Real.exp_pos (-t)
  have hl : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  obtain ⟨hr, hi⟩ := h (Real.exp (-t)) ⟨hp, hl⟩
  simp only [fourth, dynRay, externalPoint, radiusPoint, one_mul, div_ofReal_re, div_ofReal_im]
  exact ⟨div_pos hr hp, div_neg_of_neg_of_pos hi hp⟩
  -- END PROOF

end LeanLibrary.ZeroRayLanding
