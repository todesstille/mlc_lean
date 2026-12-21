module

public import LeanLibrary.ComplexDynamics.FlightSelection.Disk

/-! FlightSelection — Selection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightSelection

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.MovingPhase LeanLibrary.TurnQuotient
variable {s z e : ℂ} {a b t : ℝ} {J : Set ℝ} {F : ℝ → ℂ → ℂ}

open scoped Classical

def root (D : ℝ) (F : ℝ → ℂ → ℂ) (t : ℝ) :=
  if h : ∃ z, z ∈ disc D ∧ F t z = 0 then h.choose else 0

theorem Estimate.read (h : Estimate D J F) (ht : t ∈ J) :
    root D F t ∈ disc D ∧ F t (root D F t) = 0 := by
  have he := (h.solves ht).exists
  rw [root,dite_eq_left he]
  exact he.choose_spec

theorem Estimate.tight (h : Estimate D J F) (ht : t ∈ J) :
    ‖root D F t+2*D‖ ≤ D/1024 :=
  h.interior ht (h.read ht).1 (h.read ht).2

theorem Estimate.compare (h : Estimate D J F) (ht : t ∈ J) (ha : a ∈ J) :
    dist (root D F a) (root D F t) ≤ 2*dist (F a (root D F t)) (F t (root D F t)) := by
  have hh {r : ℝ} (hr : r ∈ J) : root D F r ∈ closedBall (-2*(D:ℂ)) (D/8) := by
    rw [mem_closedBall,dist_eq_norm,neg_mul,sub_neg_eq_add]
    linarith [h.tight hr,h.pos]
  have hl := (h.small ha).lipschitz (hh ha) (hh ht)
  rw [(h.read ha).2,sub_zero] at hl
  have he : dist (root D F t - F a (root D F t)) (root D F t) =
      dist (F a (root D F t)) (F t (root D F t)) := by
    rw [(h.read ht).2,dist_zero_right,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  linarith [dist_triangle (root D F a) (root D F t - F a (root D F t)) (root D F t)]

theorem Estimate.continuous (h : Estimate D J F) : ContinuousOn (root D F) J := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp
    (h.heights _ (h.read ht).1 _ ht) (ε/2) (by linarith)
  exact ⟨δ,hδ,fun a ha hl => (h.compare ht ha).trans_lt (by linarith [hh ha hl])⟩

end LeanLibrary.FlightSelection
