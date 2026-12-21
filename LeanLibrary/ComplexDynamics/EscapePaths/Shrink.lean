module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstHorn

public import LeanLibrary.ComplexDynamics.MarkedHorn.Spread

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

/-- Control relative to any single omitted point, even when it belongs
to the frontier. The same constant works for every inverse disk. -/
theorem omitted (d : Disk g a R) (hm : MapsTo g (ball a R) D) (hc : c ∉ D)
    (ht : τ ≤ 1/64) (hu : u ∈ ball a (τ*R)) :
    dist (g u) (g a) ≤ 16*τ*dist (g a) c := by
  have hr := d.positive
  have ht' : 0 < τ := pos_of_mul_pos_left (dist_nonneg.trans_lt (mem_ball.mp hu)) hr.le
  have h : R*‖deriv g a‖/4 ≤ ‖c-g a‖ := by
    by_contra! h
    obtain ⟨z,hz,rfl⟩ := MarkedHorn.quarter d h
    exact hc (hm hz)
  have hl := mem_ball.mp hu
  rw [dist_eq_norm] at hl
  have hb := (d.bounds (ball_subset_ball (by nlinarith : τ*R ≤ R) hu)).2
  have hx : ‖u-a‖/R < 1/2 := by rw [div_lt_iff₀ hr]; nlinarith
  have hh : 1/4 ≤ (1-‖u-a‖/R)^2 := by nlinarith
  rw [dist_eq_norm,dist_comm (g a) c,dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_right hl.le (norm_nonneg (deriv g a)),
    mul_le_mul_of_nonneg_left h ht'.le, mul_le_mul_of_nonneg_left hh (norm_nonneg (g u-g a))]

/-- Tiny source subdisks give arbitrarily small *relative* oscillation.
This simultaneously yields absolute control in a bounded domain and
collapse at any omitted boundary point at fixed target radius. -/
theorem disk_shrink (d : Disk g a R) (hm : MapsTo g (ball a R) D)
    (ht : τ ≤ 1/64) (he : 64*τ ≤ ε) (hs : S ⊆ g '' ball a (τ*R)) :
    closure S ⊆ D ∧ ∀ x ∈ S, ∀ z ∈ S, ∀ c ∉ D, dist z x ≤ ε * dist x c := by
  have hr := d.positive
  have hsub : closedBall a (τ*R) ⊆ ball a R :=
    closedBall_subset_ball (by nlinarith)
  have hcl := ((isCompact_closedBall a (τ*R)).image_of_continuousOn
    (d.analytic.continuousOn.mono hsub)).isClosed
  refine ⟨(closure_minimal (hs.trans (image_mono ball_subset_closedBall)) hcl).trans
    (image_subset_iff.mpr (hm.mono_left hsub)),?_⟩
  intro x hx z hz c hc
  obtain ⟨u,hu,rfl⟩ := hs hx
  obtain ⟨w,hw,rfl⟩ := hs hz
  have ht' : 0 < τ := pos_of_mul_pos_left (dist_nonneg.trans_lt (mem_ball.mp hu)) hr.le
  have hx' := omitted d hm hc ht hu
  have hz' := omitted d hm hc ht hw
  have h : dist (g a) c ≤ 2 * dist (g u) c := by
    have hh := dist_triangle (g a) (g u) c
    rw [dist_comm (g a) (g u)] at hh
    nlinarith [dist_nonneg (x := g a) (y := c)]
  have hh := dist_triangle (g w) (g a) (g u)
  rw [dist_comm (g a) (g u)] at hh
  linarith [mul_le_mul_of_nonneg_left h ht'.le,
    mul_le_mul_of_nonneg_right he (dist_nonneg (x := g u) (y := c))]

end LeanLibrary.EscapePaths
