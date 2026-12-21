module

public import LeanLibrary.ComplexDynamics.EscapePaths.Variation

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

variable {L : ℂ → ℂ}

/-- One annulus for all exit lengths. -/
theorem Sheet.annulus (s : Sheet F D) :
    ∃ m > 0, ∃ M > 0, ∀ k v, Exit F D (k+1) v → m ≤ ‖v‖ ∧ ‖v‖ ≤ M := by
  obtain ⟨M,hM⟩ := s.bd.exists_norm_le
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), ‖F z‖ < 1 :=
    (s.hol 0 s.inside).continuousAt.norm.eventually (gt_mem_nhds (by simp [s.fixed]))
  obtain ⟨m,hm,hb⟩ := Metric.eventually_nhds_iff_ball.mp ((s.op.eventually_mem s.inside).and hh)
  refine ⟨m,hm,max 1 M,lt_max_of_lt_left one_pos,fun k v e =>
    ⟨le_of_not_gt fun h => ?_,(hM v (e.before _ (Nat.zero_lt_succ k))).trans (le_max_right _ _)⟩⟩
  have hx (n : ℕ) : mark F n v ∈ ball (0:ℂ) m := by
    induction n with
    | zero => exact mem_ball_zero_iff.mpr h
    | succ n ih =>
      rw [mem_ball_zero_iff,advance,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb _ ih).2.le).trans_lt h
  exact e.exit (hb _ (hx _)).1

theorem Sheet.log_bound (s : Sheet F D) :
    ∃ B > 0, ∀ k z, Exit F D (k+1) (target z) → |z.im| ≤ B := by
  obtain ⟨m,hm,M,hM,ha⟩ := s.annulus
  refine ⟨|Real.log m| + |Real.log M| + 1,by positivity,?_⟩
  intro k z hz
  obtain ⟨hl,hu⟩ := ha k _ hz
  rw [target_norm,← Real.log_le_iff_le_exp hm] at hl
  rw [target_norm,← Real.le_log_iff_exp_le hM] at hu
  have hp : 1 < 2*Real.pi := by linarith [Real.pi_gt_three]
  rw [abs_le]
  constructor <;> nlinarith [neg_abs_le (Real.log m),le_abs_self (Real.log M),
    abs_nonneg (Real.log m),abs_nonneg (Real.log M)]

def shifted (L : ℂ → ℂ) (u : ℂ) (X : ℝ) := u+X-L (u+X)

theorem Logarithm.right (h : Logarithm L r) (hu : r+1 ≤ u.im) :
    Tendsto (fun X => (shifted L u X).re) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro A
  have hl := Real.isLittleO_log_id_atTop.bound (show 0 < (1/8:ℝ) by norm_num)
  have ht : Tendsto (fun X : ℝ => 1+X) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  filter_upwards [ht.eventually hl,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (2*(A-u.re+(L u).re+3))] with X hX hx hA
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+X)] at hX
  have h' := (le_abs_self _).trans ((abs_re_le_norm _).trans (h.variation hu hx))
  simp only [shifted,sub_re,add_re,ofReal_re] at h' ⊢
  linarith [le_abs_self (Real.log (1+X))]

theorem Branch.reduced (h : Branch F D k g r) (s : Sheet F D)
    (he : ∀ z ∈ high r, target (L z) = g z) (hu : u ∈ high r) (X : ℝ) :
    F (mark F k (g (u+X))) = target (shifted L u X) := by
  have hx : u+X ∈ high r := by simpa [high] using hu
  have hn := (h.exit hx).param s
  apply mul_left_cancel₀ hn
  rw [← advance,(h.sol _ hx).2,← he _ hx,shifted,target,target,target,turn,turn,turn,
    ← Complex.exp_add]
  congr 1
  ring

end LeanLibrary.EscapePaths
