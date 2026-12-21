module

public import LeanLibrary.ComplexDynamics.EscapePaths.ClosedLog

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

open TauCeti

theorem ClosedLog.farther (hb : Continuous b) (h : b 1 = b 0)
    (hz : ∀ t, ‖b t‖ < ‖w‖) : ClosedLog (fun t => b t - w) := by
  let G (p : J × J) := timePoint p.1 * b p.2 - w
  have hc : Continuous G :=
    ((timePoint_cont.comp continuous_fst).mul (hb.comp continuous_snd)).sub continuous_const
  have hn (p : J × J) : G p ≠ 0 := by
    refine sub_ne_zero.mpr (ne_of_apply_ne norm (ne_of_lt ?_))
    rw [norm_mul]
    have hu : ‖timePoint p.1‖ ≤ 1 := by
      rw [timePoint,norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
      exact p.1.property.2
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt (hz _)
  have he (t : J) : G (t,1) = G (t,0) := by simp [G,h]
  have hw : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hz 0))
  have hl : ClosedLog (fun t => G (0,t)) :=
    ⟨fun _ => Complex.log (-w),continuous_const,rfl,fun _ => by
      simp [Complex.exp_log (neg_ne_zero.mpr hw),G,timePoint]⟩
  simpa [G,timePoint] using hl.slide hc hn he

/-- An elementary logarithm obstruction puts the entire obstacle
inside the maximal radius attained by a winding-one loop. -/
theorem Loop.encloses (h : Loop D b) (hp : IsPathConnected D) (h0 : (0:ℂ) ∈ D)
    (hw : w ∈ D) : ∃ t, ‖w‖ ≤ ‖target (b t)‖ := by
  by_contra! hh
  obtain ⟨p,hp'⟩ := hp.joinedIn _ hw _ h0
  let G (z : J × J) := target (b z.2) - p z.1
  have hb : target (b 1) = target (b 0) := by
    rw [h.shift]; simpa using target_nat (b 0) 1
  have hc : Continuous G :=
    ((target_cont.comp h.cont).comp continuous_snd).sub (p.continuous.comp continuous_fst)
  have hn (z : J × J) : G z ≠ 0 :=
    sub_ne_zero.mpr fun he => h.outside z.2 (subset_closure (he.symm ▸ hp' z.1))
  have he (t : J) : G (t,1) = G (t,0) := by simp [G,hb]
  have hl : ClosedLog (fun t => G (0,t)) := by
    simp only [G,p.source]
    exact ClosedLog.farther (target_cont.comp h.cont) hb hh
  exact h.no_log (by simpa [G,Function.comp_def] using hl.slide hc hn he)

theorem Loop.maximum (h : Loop D b) (hp : IsPathConnected D) (h0 : (0:ℂ) ∈ D) :
    ∃ t : J, ∀ w ∈ closure D, ‖w‖ ≤ ‖target (b t)‖ := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (target_cont.comp h.cont).norm.continuousOn
  refine ⟨t,?_⟩
  have hh : D ⊆ closedBall 0 ‖target (b t)‖ := by
    intro w hw
    obtain ⟨s,hs⟩ := h.encloses hp h0 hw
    exact mem_closedBall_zero_iff.mpr (hs.trans (ht (mem_univ s)))
  exact fun _ hw => mem_closedBall_zero_iff.mp ((closure_minimal hh isClosed_closedBall) hw)

end LeanLibrary.EscapePaths
