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

theorem ray_continuous (r : ℝ) : Continuous (rayPath r) := by
  -- BEGIN PROOF
  have ht : Continuous (fun p : unitInterval × puncturedPlane => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun p : unitInterval × puncturedPlane => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hd : ∀ p : unitInterval × puncturedPlane, ‖p.2.val‖ ≠ 0 :=
    fun p => norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp p.2.property)
  exact (Complex.continuous_ofReal.comp
    ((((continuous_const.sub ht).mul continuous_const).div hw.norm hd).add ht)).mul hw
  -- END PROOF

end LeanLibrary.PositiveOrientation
