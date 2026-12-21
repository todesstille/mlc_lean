module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Capture

/-! Backwards uniqueness locates the critical mark relative to the left edge. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

variable {X Y : ℂ → ℂ} {j N : ℕ} {t : ℂ}

theorem critical_predecessor (hi : Input h a) (hc : tracked h a (n+1)) (hw : w ∈ localDisk)
    (he : twist h (turn a) w = orbit h a (n+1)) : w = orbit h a n := by
  have hx := FixedPointFactor.scaled_local hi.window_mem hw
  have hy : turn a*w ∈ ball (0:ℂ) (3/20) := ball_subset_ball (by norm_num [radius] : radius ≤ 3/20) hx
  have hz := mem_ball_zero_iff.mpr (hc n (Nat.le_succ n))
  rw [orbit_step] at he
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (large_univalence hi.base hy hz he)

theorem marked_left (hL : Long h a D N X Y) (hi : Input h a)
    (hd : MapsTo Y (wide N) localDisk) (hc : tracked h a n) (ht : t ∈ wide N)
    (he : Y t = orbit h a n) : t.re + 1/32 ≤ (n:ℝ) := by
  induction n generalizing t with
  | zero =>
    have hz := hd ht
    rw [he] at hz
    change criticalValue ∈ localDisk at hz
    norm_num [criticalValue,localDisk,mem_ball_zero_iff,radius,norm_div] at hz
  | succ n ih =>
    push_cast
    by_cases hw : t-1 ∈ wide N
    · have hq := (hL.abel _ hw _ ht).mpr (sub_add_cancel t 1)
      have hs := critical_predecessor hi hc (hd hw) (hq.trans he)
      have hu := ih (fun i hx => hc i (Nat.le_succ_of_le hx)) hw hs
      rw [sub_re,one_re] at hu
      linarith
    have hu := ht.2
    simp only [wide,mem_ofPred_eq,sub_re,one_re,not_and] at hw
    by_contra! hbad
    exact (hw (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by linarith)

theorem marked_unique (hL : Long h a D N X Y) (hn : 2*n ≤ N)
    (ht : t ∈ ball (atIndex n) (n:ℝ)) (he : Y t = orbit h a j) :
    ∃! w : ℂ, w ∈ wide N ∧ Y w = orbit h a j :=
  ⟨t,⟨index_ball hn ht,he⟩,fun _ hw => hL.univalent hw.1 (index_ball hn ht) (hw.2.trans he.symm)⟩

end LeanLibrary.CriticalTransit
