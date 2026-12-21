module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem uniform_escape_probe {c : ℂ} {r : ℝ} (hc : IsCompact (juliaBoundary c)) (hr : 0 < r)
    (hp : ∀ x ∈ juliaBoundary c, ∃ w ∈ outside c, dist w x < r/2) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ juliaBoundary c,
      ∃ w, dist w x < r ∧ M < ‖(quadraticMap c)^[n] w‖ := by
  -- BEGIN PROOF
  have hr' : 0 < r / 2 := by positivity
  have hcover : juliaBoundary c ⊆ ⋃ y : juliaBoundary c, ball y.val (r / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr'⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover
    (fun y : juliaBoundary c => ball y.val (r / 2)) (fun _ => isOpen_ball) hcover
  have hT' : ∀ᶠ n : ℕ in atTop, ∀ y ∈ T,
      ∃ w, dist w y.val < r / 2 ∧ M < ‖(quadraticMap c)^[n] w‖ := by
    apply (Filter.eventually_all_finset T).mpr
    intro y hy
    obtain ⟨w, hw, hd⟩ := hp y.val y.property
    have he : ∀ᶠ n : ℕ in atTop, M < ‖(quadraticMap c)^[n] w‖ :=
      (outside_criterion.mp hw) (eventually_gt_atTop M)
    exact he.mono fun n hn => ⟨w, hd, hn⟩
  filter_upwards [hT'] with n hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hT hx)
  obtain ⟨w, hw, he⟩ := hn y hy
  have hd : dist y.val x < r / 2 := by simpa only [dist_comm y.val x] using mem_ball.mp hxy
  exact ⟨w, (dist_triangle w y.val x).trans_lt (by linarith), he⟩
  -- END PROOF

end LeanLibrary.JuliaExpansion
