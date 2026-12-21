module

public import LeanLibrary.ComplexDynamics.EscapePaths.EastUnique

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

def slice (X : ℂ → ℂ) (p : ℂ) (j : ℤ) (z : ℂ) := X (p + j + z)

/-- The incoming slice, uniform over every possible logarithm at the
end of the preceding path. The shift in its argument is exact. -/
theorem RightInverse.slice (h : RightInverse F D Y X c r)
    (a p : ℂ) (R B : ℝ) (he : 0 < ε) :
    ∀ᶠ j : ℤ in atTop, ∀ m : ℤ,
      AnalyticOnNhd ℂ (EscapePaths.slice X p (j-m)) (closedBall (a+m) R) ∧
      ∀ z ∈ closedBall (a+m) R, B < (p+(↑(j-m):ℂ)+z).re ∧
        ‖EscapePaths.slice X p (j-m) z - c‖ < ε ∧
        EscapePaths.slice X p (j-m) z ∈ D ∧
        turn z * F (EscapePaths.slice X p (j-m) z) = target p := by
  obtain ⟨L,hL⟩ := east_bound (Metric.tendsto_nhds.mp h.limit ε he)
  let T := max B (max r L)
  filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (T-p.re-a.re+R))] with j hj m
  have hb (z : ℂ) (hz : z ∈ closedBall (a+m) R) :
      T < (p+(↑(j-m):ℂ)+z).re := by
    have hu := (abs_le.mp (abs_re_le_norm (z-(a+m)))).1
    rw [mem_closedBall,dist_eq_norm] at hz
    rw [sub_re,add_re,intCast_re] at hu
    change T-p.re-a.re+R < (j:ℝ) at hj
    rw [add_re,add_re,intCast_re,Int.cast_sub]
    linarith
  have H (z : ℂ) (hz : z ∈ closedBall (a+m) R) :=
    max_lt_iff.mp (hb _ hz)
  constructor
  · intro z hz
    exact (h.hol _ (show p+(↑(j-m):ℂ)+z ∈ far r from (max_lt_iff.mp (H z hz).2).1)).comp
      (f := fun z : ℂ => p+(↑(j-m):ℂ)+z) (analyticAt_const.add analyticAt_id)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (H z hz).2
    refine ⟨(H z hz).1,?_,h.inside h₁,?_⟩
    · rw [← dist_eq_norm]; exact hL _ h₂
    · unfold EscapePaths.slice
      rw [h.right _ h₁,← sub_neg_eq_add,target_div,target_shift,show target (-z) = turn z by simp [target],
        mul_div_cancel₀ _ (show turn z ≠ 0 from Complex.exp_ne_zero _)]

end LeanLibrary.EscapePaths
