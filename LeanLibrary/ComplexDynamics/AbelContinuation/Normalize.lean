module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem abel_translate {h Φ : ℂ → ℂ} {P : Set ℂ}
    (ha : IsAbelFatouCoordOn h Φ P) (c : ℂ) :
    IsAbelFatouCoordOn h (fun z => Φ z + c) P := by
  -- BEGIN PROOF
  refine isAbelFatouCoordOn_iff.mpr ⟨ha.isOpen, ?_, ?_, ha.mapsTo, ?_⟩
  · intro z hz
    exact (ha.analyticOnNhd z hz).fun_add analyticAt_const
  · intro z hz w hw he
    exact ha.injOn hz hw (add_right_cancel he)
  · intro z hz
    rw [ha.map_apply hz]
    ring
  -- END PROOF

end LeanLibrary.AbelContinuation
