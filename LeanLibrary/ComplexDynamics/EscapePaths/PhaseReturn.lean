module

public import LeanLibrary.ComplexDynamics.EscapePaths.Slice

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

theorem phase_diff (h : turn u = turn w) : ∃ m : ℤ, u = w + m := by
  obtain ⟨m,hm⟩ := target_diff (u := -u) (w := -w) (by simp [target,h])
  exact ⟨-m,by push_cast; linear_combination -hm⟩

/-- At the end of the return path the actual lifted phase can have
an arbitrary extra integer. Changing the slice index by the opposite
integer leaves the matching equation unchanged. -/
theorem Transfer.endpoints (h : Transfer F D k u v w c g Y X r τ)
    (hl : LocalLog A w R) (hq : Continuous q) (h0 : q 0 = u) (hn : ∀ t, target (q t) ∉ D) :
    ∃ (j : ℕ → ℤ) (f : ℕ → J → ℂ) (a : ℕ → ℂ),
      Tendsto j atTop atTop ∧ Tendsto a atTop (𝓝 (-A w)) ∧
      (∀ n, Continuous (f n)) ∧ (∀ n, f n 0 = g (u+n)) ∧
      (∀ n t, f n t ∈ Fiber F D (target (q t)) (k+1)) ∧
      ∀ᶠ n in atTop, turn (a n) = f n 1 ∧
        ∀ z, turn z = f n 1 → ∃ m : ℤ, z = a n + m ∧
          phaseMark F k z = slice X (q 1) (j n-m) z := by
  obtain ⟨j,f,hj,hf,hb,ht,hu,_,he⟩ := h.returnPath hl hq h0 hn
  have hw : Tendsto (fun n => f n 1) atTop (𝓝 w) := hu.tendsto_at 1
  have hi : Tendsto j atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [hj.eventually (eventually_ge_atTop (m:ℝ))] with n hn'
    exact_mod_cast hn'
  refine ⟨j,f,fun n => -A (f n 1),hi,
    ((hl.hol w (mem_closedBall_self hl.pos.le)).continuousAt.tendsto.comp hw).neg,
    hf,hb,ht,?_⟩
  filter_upwards [he] with n hh
  have hx : turn (-A (f n 1)) = f n 1 := hl.right _ (hh.2.1 1)
  refine ⟨hx,fun z hz => ?_⟩
  obtain ⟨m,hm⟩ := phase_diff (hz.trans hx.symm)
  refine ⟨m,hm,?_⟩
  rw [phaseMark,comp_apply,hz,hh.2.2,slice,candidate,hm,Int.cast_sub]
  congr 1
  ring

end LeanLibrary.EscapePaths
