module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Defs

public section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

theorem invariant_inside {S : Set ℂ} {c a : ℂ} {m : ℕ} {r : ℝ} (hm : 0 < m)
    (ho : IsOpen S) (hi : S ⊆ ball a r) (hf : MapsTo ((quadraticMap c)^[m]) S S) :
    S ⊆ interior (filled c) := by
  -- BEGIN PROOF
  refine interior_maximal ?_ ho
  intro z hz
  by_contra hfilled
  have hindex : Tendsto (fun n : ℕ => m * n) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ m * n := Nat.mul_le_mul_right n hm
  have hescape : Tendsto (fun n : ℕ => ‖(quadraticMap c)^[m*n] z‖) atTop atTop :=
    (outside_criterion.mp (outside_iff.mpr hfilled)).comp hindex
  obtain ⟨n, hn⟩ := tendsto_atTop.mp hescape (r + ‖a‖) |>.exists
  have hball : (quadraticMap c)^[m*n] z ∈ ball a r := by
    rw [iterate_mul]
    exact hi (hf.iterate n hz)
  have hbound : ‖(quadraticMap c)^[m*n] z‖ < r + ‖a‖ := by
    calc
      ‖(quadraticMap c)^[m*n] z‖ = dist ((quadraticMap c)^[m*n] z) 0 := (dist_zero_right _).symm
      _ ≤ dist ((quadraticMap c)^[m*n] z) a + dist a 0 := dist_triangle _ _ _
      _ < r + ‖a‖ := by
        rw [dist_zero_right]
        linarith [mem_ball.mp hball]
  exact hbound.not_ge hn
  -- END PROOF

end LeanLibrary.ParabolicIsolation
