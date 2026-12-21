module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhaseDisks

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

theorem turn_add_int (z : ℂ) (m : ℤ) : turn (z+m) = turn z := by
  have he : turn m = 1 := turn_one_iff.mpr ⟨m,rfl⟩
  unfold turn at he
  rw [turn,turn,mul_add,Complex.exp_add,he,mul_one]

theorem MarkedPath.translate (a : MarkedPath F D k b q) (m : ℤ) :
    MarkedPath F D k (fun t => b t + m) q :=
  ⟨a.cont.add continuous_const,a.outside,fun t => by rw [turn_add_int]; exact a.fiber t⟩

theorem phase_deriv (s : Sheet F D) (hw : w ∈ phaseDomain F D k) (m : ℤ) :
    deriv (phaseMark F k) (w+m) = deriv (phaseMark F k) w := by
  have hu : w+m ∈ phaseDomain F D k := by
    change Active _ _ _ (turn (w+m))
    rw [turn_add_int]; exact hw
  have hd := (s.phase_analytic k _ hu).differentiableAt.hasDerivAt.comp w
    ((hasDerivAt_id' w).add_const (m:ℂ))
  have he : phaseMark F k ∘ (fun z : ℂ => z+m) = phaseMark F k := by
    ext z : 1
    simp [phaseMark,turn_add_int]
  simpa only [he,mul_one] using hd.deriv.symm

/-- Neither the radius nor the tolerance depends on the integer
accumulated while lifting through the parameter exponential. -/
theorem PhaseDisks.translate (h : PhaseDisks F D k b r δ) (s : Sheet F D) (m : ℤ) :
    PhaseDisks F D k (fun t => b t + m) r δ := by
  have shift (t : J) {z : ℂ} (hz : z ∈ closedBall (b t + m) (2*r)) :
      z-m ∈ phaseDomain F D k := by
    apply h.fits _ (mem_range_self t)
    simpa [mem_closedBall,dist_eq_norm,sub_add_eq_sub_sub,sub_right_comm z (m:ℂ) (b t)] using hz
  refine ⟨h.pos,h.lower,h.regular,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩ z hz
    have hh := shift t hz
    rw [← sub_add_cancel z (m:ℂ)]
    change Active _ _ _ (turn (z-m+m))
    rw [turn_add_int]; exact hh
  · rintro _ ⟨t,rfl⟩
    have ht := h.fits _ (mem_range_self t) (mem_closedBall_self (by linarith [h.pos]))
    rw [phase_deriv s ht]
    exact h.slope _ (mem_range_self t)
  · rintro _ ⟨t,rfl⟩ z hz
    have ht := h.fits _ (mem_range_self t) (mem_closedBall_self (by linarith [h.pos]))
    rw [phase_deriv s ht,← sub_add_cancel z (m:ℂ),phase_deriv s (shift t hz)]
    apply h.variation _ (mem_range_self t)
    simpa [mem_closedBall,dist_eq_norm,sub_add_eq_sub_sub,sub_right_comm z (m:ℂ) (b t)] using hz

end LeanLibrary.EscapePaths
