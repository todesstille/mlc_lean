module

public import LeanLibrary.ComplexDynamics.SecondPhaseBand.Altitude

/-! SecondPhaseBand — Disc. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhaseBand


open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.RotationTree LeanLibrary.ReturnAltitude LeanLibrary.RotationInverse
open LeanLibrary.BlockFraction LeanLibrary.LiftedFamily LeanLibrary.PrimaryCubicUpper
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
variable {q m n : ℕ} {u w v z e : ℂ} {B T : ℝ}

/-- Cover a physical disc around every center of norm at most one.
The inverse estimate has no dependence on the second denominator. -/
theorem disc :
    ∀ᶠ q : ℕ in atTop, ∀ v w : ℂ, ‖v‖ ≤ 1 →
    (q:ℝ)^3 * dist w (plane q v) ≤ 1 →
    ∃ u : ℂ, plane q u = w ∧
      3 * dist u v ≤ (q:ℝ)^3 * dist w (plane q v) ∧
      (q:ℝ)^3 * dist w (plane q v) ≤ 42 * dist u v := by
  filter_upwards [MeridianArc.scale 2,open_chart (show (0:ℝ) < 2 by norm_num),
    eventually_gt_atTop 0] with q h ho hq
  intro v w hv hw
  have hh : 0 < (q:ℝ)^3 := by positivity
  let S := closedBall (plane q v) (1/(q:ℝ)^3)
  have he : (S ∩ (plane q '' ball 0 2)).Nonempty :=
    ⟨plane q v,mem_closedBall_self (by positivity),v,mem_ball_zero_iff.mpr (by linarith),rfl⟩
  have hx : S ⊆ plane q '' ball 0 2 := by
    refine crossing (convex_closedBall _ _).isPreconnected ho.1 ho.2 he ?_
    intro z hz hmem
    have hu := (le_div_iff₀' hh).mp (mem_closedBall.mp hmem)
    have hd := (h z v hz.le (by linarith)).1
    have hn := dist_triangle z v 0
    rw [dist_zero_right,dist_zero_right] at hn
    linarith
  obtain ⟨u,hu,rfl⟩ := hx (mem_closedBall.mpr ((le_div_iff₀' hh).mpr hw))
  exact ⟨u,rfl,h u v (mem_ball_zero_iff.mp hu).le (by linarith)⟩

end LeanLibrary.SecondPhaseBand
