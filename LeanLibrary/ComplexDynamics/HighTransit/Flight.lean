module

public import LeanLibrary.ComplexDynamics.HighTransit.Clearance

/-! Finite inverse flight before projecting the translated point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- A legal segment on the lift, including its endpoint. -/
structure Flight (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (n : ℕ) (u v : ℂ) : Prop where
  end_eq : (liftMap h a)^[n] u = v
  stays : ∀ i ≤ n, (liftMap h a)^[i] u ∈ theta a D

theorem inverse_step (p : Passage h a D R ρ W) (hv : closedBall v 3 ⊆ theta a D) :
    ∃ u ∈ theta a D, liftMap h a u = v ∧ ‖u-(v-1)‖ ≤ 1/4 := by
  have hc : closedBall (v-1) 2 ⊆ theta a D := by
    refine subset_trans ?_ hv
    intro z hz
    rw [mem_closedBall] at hz ⊢
    have hh : dist (v-1) v = 1 := by rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_one]
    linarith [dist_triangle z (v-1) v]
  have hi := p.lift.injective.mono (ball_subset_closedBall.trans hc)
  have he : ∀ z ∈ closedBall (v-1) 2, ‖liftMap h a z - (v+(z-(v-1)))‖ ≤ 2/4 := by
    intro z hz
    rw [show v+(z-(v-1))=z+1 by ring]
    exact (p.shift z (hc hz)).trans (by norm_num)
  obtain ⟨u,hu,hu'⟩ := covers (p.lift.analytic.mono hc) hi (by norm_num) he
    (mem_ball_self (by norm_num : (0:ℝ) < 2/2))
  have hm := hc (ball_subset_closedBall hu)
  have h := p.shift _ hm
  rw [error,hu',norm_sub_rev] at h
  exact ⟨u,hm,hu',by rw [show u-(v-1)=u+1-v by ring];exact h⟩

theorem backtrack (p : Passage h a D R ρ W) (n : ℕ)
    (hx : closedBall x (2*(n:ℝ)+2) ⊆ theta a D) :
    ∃ u, Flight h a D n u x ∧ ‖u-(x-n)‖ ≤ n/4 := by
  induction n with
  | zero =>
    refine ⟨x,⟨rfl,?_⟩,by simp⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hx (mem_closedBall_self (by norm_num))
  | succ n ih =>
    rw [Nat.cast_succ] at hx ⊢
    obtain ⟨v,hv,hd⟩ := ih ((closedBall_subset_closedBall (by linarith)).trans hx)
    have hh : closedBall v 3 ⊆ theta a D := by
      intro z hz
      have he := norm_add_le (v-(x-n)) (-(n:ℂ))
      rw [show v-(x-n)+ -(n:ℂ)=v-x by ring,norm_neg,norm_natCast,← dist_eq_norm] at he
      apply hx
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z v x,Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨u,hu,he,hb⟩ := inverse_step p hh
    refine ⟨u,⟨by rw [iterate_succ_apply,he,hv.end_eq],?_⟩,?_⟩
    · rintro (_|i) hi
      · exact hu
      rw [iterate_succ_apply,he];exact hv.stays i (Nat.le_of_succ_le_succ hi)
    · rw [Nat.cast_succ,show u-(x-(n+1))=u-(v-1)+(v-(x-n)) by ring]
      exact (norm_add_le _ _).trans (by linarith)

end LeanLibrary.HighTransit
