module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Defs

public section

namespace LeanLibrary.ExternalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization

theorem coord_norm {g : ℂ → ℂ} {c w : ℂ} (hm : MapsTo (diskCoord g) (outside c) puncturedBall)
    (hw : w ∈ outside c) : 0 < ‖diskCoord g w‖ ∧ ‖diskCoord g w‖ < 1 := by
  -- BEGIN PROOF
  have hz := hm hw
  exact ⟨norm_pos_iff.mpr (fun he ↦ hz.2 (mem_singleton_iff.mpr he)),
    mem_ball_zero_iff.mp hz.1⟩
  -- END PROOF

end LeanLibrary.ExternalCoordinate
