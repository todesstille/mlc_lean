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

theorem radial_log_start {H : ℂ → ℂ} {r : ℝ} (hw : windingOne H r)
    (hc : Continuous (rayPath r)) (hs : ∀ w : puncturedPlane, circleBase r w ∈ sphere (0 : ℂ) r) :
    ∃ B : puncturedPlane → ℂ, Continuous B ∧
      ∀ w : puncturedPlane, Complex.exp (B w) = radialQuotient H r (0,w) := by
  -- BEGIN PROOF
  obtain ⟨A, hA, he⟩ := hw
  have hb : Continuous (circleBase r) := hc.comp (continuous_const.prodMk continuous_id)
  exact ⟨A ∘ circleBase r, hA.comp_continuous hb hs, fun w => he _ (hs w)⟩
  -- END PROOF

end LeanLibrary.PositiveOrientation
