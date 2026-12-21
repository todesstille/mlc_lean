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

theorem secant_properties {H : ℂ → ℂ} (hc : Continuous H) (hi : Injective H) :
    ContinuousOn (secant H) puncturedPlane ∧ ∀ w ∈ puncturedPlane, secant H w ≠ 0 := by
  -- BEGIN PROOF
  have hn (w : ℂ) (hw : w ∈ puncturedPlane) : w ≠ 0 :=
    fun he ↦ hw (mem_singleton_iff.mpr he)
  refine ⟨?_, fun w hw ↦ div_ne_zero (sub_ne_zero.mpr (hi.ne (hn w hw))) (hn w hw)⟩
  exact (hc.continuousOn.sub continuousOn_const).div continuousOn_id hn
  -- END PROOF

end LeanLibrary.PositiveOrientation
