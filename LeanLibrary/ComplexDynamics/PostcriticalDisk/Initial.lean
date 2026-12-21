module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem initial_inverse (c x : ℂ) (R : ℝ) : DiskInverse c x 0 R (fun z => x + R*z) := by
  -- BEGIN PROOF
  refine ⟨?_, by simp, ?_⟩
  · intro z hz
    fun_prop
  · intro z hz
    simp only [iterate_zero_apply]
  -- END PROOF

end LeanLibrary.PostcriticalDisk
