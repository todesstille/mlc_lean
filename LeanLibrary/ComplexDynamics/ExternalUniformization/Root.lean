module

public import LeanLibrary.ComplexDynamics.ExternalUniformization.Defs

public section

namespace LeanLibrary.ExternalUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape

theorem disk_has_root {w : ℂ} (hw : w ∈ puncturedBall) :
    ∃ z ∈ puncturedBall, z^2 = w := by
  -- BEGIN PROOF
  obtain ⟨z, he⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : (0 : ℕ) < 2)
  have hn : ‖z‖ ^ 2 < 1 := by
    rw [← norm_pow, he]
    exact mem_ball_zero_iff.mp hw.1
  refine ⟨z, ⟨mem_ball_zero_iff.mpr (lt_of_not_ge (fun hz ↦ hn.not_ge (one_le_pow₀ hz))), ?_⟩, he⟩
  intro hz
  have hz₀ : z = 0 := mem_singleton_iff.mp hz
  apply hw.2
  rw [← he, hz₀]
  simp
  -- END PROOF

end LeanLibrary.ExternalUniformization
