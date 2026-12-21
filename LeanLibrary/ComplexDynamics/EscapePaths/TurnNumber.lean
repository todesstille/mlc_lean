module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalLog

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

local notation "east" => Filter.comap Complex.re atTop
variable {A q X Y L : ℂ → ℂ} {f : ℕ → J → ℂ} {p₀ : J → ℂ} {m : ℕ → ℤ}

/-- The integer to be absorbed by the second passage. It need not
coincide with the number of turns, since the continued logarithm
can itself wind. -/
theorem LocalLog.turn_number (h : LocalLog A v R) (hu : r+1 ≤ u.im)
    (hl : Logarithm L r) (he : ∀ z ∈ high r, target (L z) = g z)
    (ht : Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 v)) :
    ∃ m : ℕ → ℤ, Tendsto (fun n => (m n : ℝ)) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, shifted L u n = u + m n - A (g (u+n)) := by
  have hc : Tendsto (fun n : ℕ => g (u+n)) atTop (𝓝 v) := by
    simpa [Function.comp_def] using ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm (n : ℕ) : ∃ m : ℤ, g (u+n) ∈ closedBall v R →
      shifted L u n = u + m - A (g (u+n)) := by
    by_cases hn : g (u+n) ∈ closedBall v R
    · have hH : u+n ∈ high r := by change r < (u+n).im; simp; linarith
      obtain ⟨j,hj⟩ := target_diff ((h.right _ hn).trans (he _ hH).symm)
      refine ⟨n+j,fun _ => ?_⟩
      simp only [shifted,ofReal_natCast,Int.cast_add,Int.cast_natCast,hj]
      ring
    · exact ⟨0,fun h => (hn h).elim⟩
  choose m hm using hm
  have hE : ∀ᶠ n : ℕ in atTop, shifted L u n = u + m n - A (g (u+n)) := by
    filter_upwards [hc.eventually (closedBall_mem_nhds v h.pos)] with n hn using hm n hn
  refine ⟨m,?_,hE⟩
  have ha := continuous_re.continuousAt.tendsto.comp ((h.hol v (mem_closedBall_self h.pos.le)).continuousAt.tendsto.comp hc)
  have hb := ((hl.right hu).comp (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_add
    (ha.sub_const u.re)
  apply hb.congr'
  filter_upwards [hE] with n hn
  simp only [comp_apply,hn,sub_re,add_re,intCast_re]; ring

theorem Branch.high_shift (h : Branch F D k g r)
    (he : ∀ z ∈ high r, target (L z) = g z)
    {B : ℝ} (hb : ∀ k z, Exit F D (k+1) (target z) → |z.im| ≤ B)
    (hu : r+1 ≤ u.im) (hB : B < u.im) (n : ℕ) :
    shifted L u n ∈ high 0 := by
  have hx : u+n ∈ high r := by change r < (u+n).im; simp; linarith
  have hh := abs_le.mp (hb k (L (u+n)) (by rw [he _ hx]; exact h.exit hx))
  simp only [shifted,ofReal_natCast,high,mem_ofPred,sub_im,add_im,natCast_im,add_zero]
  linarith

end LeanLibrary.EscapePaths
