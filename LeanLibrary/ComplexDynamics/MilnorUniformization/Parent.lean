module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Defs

public section

namespace LeanLibrary.MilnorUniformization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency

theorem satellite_from_drop {p : ℕ} {b z : ℂ} {F : ℂ → ℂ}
    (h : Extends p b F) (hs : SatelliteMark p (F 1) z) :
    IsSatellite p (region p b) := by
  -- BEGIN PROOF
  obtain ⟨d, k, a, l, G, hd, hk, hp, ha, hG, hr, hroot⟩ := parent_exists hs
  have hlt : d < p := by
    calc
      d = d * 1 := (Nat.mul_one d).symm
      _ < d * k := Nat.mul_lt_mul_of_pos_left hk hd
      _ = p := hp.symm
  have hl : l ∈ closedDisk := by
    simpa only [closedDisk, mem_closedBall, dist_zero_right] using (unit_root hk hr).1.le
  have h1 : (1 : ℂ) ∈ closedDisk := by simp [closedDisk]
  refine ⟨d, region d a, hlt, ⟨a, ha, rfl⟩, F 1, ?_, ?_⟩
  · rw [← hroot, ← hG.image]
    exact mem_image_of_mem G hl
  · rw [← h.image]
    exact mem_image_of_mem F h1
  -- END PROOF

end LeanLibrary.MilnorUniformization
