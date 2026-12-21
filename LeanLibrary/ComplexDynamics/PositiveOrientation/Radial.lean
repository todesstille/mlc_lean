module

public import LeanLibrary.ComplexDynamics.PositiveOrientation.Defs

public section

namespace LeanLibrary.PositiveOrientation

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
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity

theorem radial_properties {H : ℂ → ℂ} {r : ℝ} (hc : Continuous (rayPath r))
    (hn : ∀ p, rayPath r p ≠ 0) (hs : ContinuousOn (secant H) puncturedPlane)
    (hz : ∀ w ∈ puncturedPlane, secant H w ≠ 0) :
    Continuous (radialQuotient H r) ∧ ∀ p, radialQuotient H r p ≠ 0 := by
  -- BEGIN PROOF
  have hm (p : unitInterval × puncturedPlane) : rayPath r p ∈ puncturedPlane :=
    fun he ↦ hn p (mem_singleton_iff.mp he)
  exact ⟨hs.comp_continuous hc hm, fun p ↦ hz _ (hm p)⟩
  -- END PROOF

end LeanLibrary.PositiveOrientation
