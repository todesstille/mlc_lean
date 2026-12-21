module

public import LeanLibrary.ComplexDynamics.IsolatedParabolicCycle.Defs

public section

namespace LeanLibrary.IsolatedParabolicCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation

theorem single_radius {c : ℂ} {m : ℕ} {a : ℂ} {δ : ℝ} (hd : 0 < δ)
    (h : UnitReturn c a m) (hi : ∃ r : ℝ, 0 < r ∧ trappedAt c a m r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), trappedAt c a m r ∧
      MapsTo ((quadraticMap c)^[m]) (ball a r) (ball a (δ/2)) := by
  -- BEGIN PROOF
  obtain ⟨R, hR, htrap⟩ := hi
  have hf := ((continuous_quadraticMap c).iterate m).continuousAt (x := a)
  obtain ⟨s, hs, hmap⟩ := Metric.continuousAt_iff.mp hf (δ / 2) (by positivity)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min R s :=
    (gt_mem_nhds (lt_min hR hs)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with r hr
  have hR' := hr.le.trans (min_le_left R s)
  have hs' := hr.le.trans (min_le_right R s)
  refine ⟨fun x hx hn => htrap x hx (fun n => ball_subset_ball hR' (hn n)), ?_⟩
  intro z hz
  have hd' := hmap ((mem_ball.mp hz).trans_le hs')
  rwa [h.fixed] at hd'
  -- END PROOF

end LeanLibrary.IsolatedParabolicCycle
