module

public import LeanLibrary.ComplexDynamics.DirectMotion.Defs

public section

namespace LeanLibrary.DirectMotion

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

theorem path_continuous {F : unitInterval × ℂ → ℂ} (hf : Continuous F) :
    Continuous (quotientPath F) := by
  -- BEGIN PROOF
  have hs : Continuous (fun p : unitInterval × puncturedPlane ↦ p.2.val) :=
    continuous_snd.subtype_val
  have h₁ := hf.comp (continuous_fst.prodMk hs)
  have h₂ : Continuous (fun p : unitInterval × puncturedPlane ↦ F (p.1, 0)) :=
    hf.comp (continuous_fst.prodMk continuous_const)
  exact (h₁.sub h₂).div hs (fun p e ↦ p.2.property (mem_singleton_iff.mpr e))
  -- END PROOF

end LeanLibrary.DirectMotion
