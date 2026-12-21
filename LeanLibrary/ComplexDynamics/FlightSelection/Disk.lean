module

public import LeanLibrary.ComplexDynamics.ReciprocalFlight.Result

/-! Selection and gluing of near-resonance solutions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightSelection

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.MovingPhase LeanLibrary.TurnQuotient
variable {s z e : ℂ} {a b t : ℝ} {J : Set ℝ} {F : ℝ → ℂ → ℂ}

def disc (D : ℝ) := closedBall (-2*(D:ℂ)) (D/4)

theorem disc_iff : s ∈ disc D ↔ ‖s+2*D‖ ≤ D/4 := by
  rw [disc,mem_closedBall,dist_eq_norm,neg_mul,sub_neg_eq_add]

structure Estimate (D : ℝ) (J : Set ℝ) (F : ℝ → ℂ → ℂ) : Prop where
  pos : 0 < D
  analytic : ∀ t ∈ J, AnalyticOnNhd ℂ (F t) (disc D)
  heights : ∀ s ∈ disc D, ContinuousOn (fun t => F t s) J
  close : ∀ t ∈ J, ∀ s ∈ disc D, ‖F t s - (s+2*D)‖ ≤ D/1024

theorem Estimate.small (h : Estimate D J F) (ht : t ∈ J) :
    Small (fun z => z - F t z) (-2*(D:ℂ)) (D/8) := by
  have hd := h.pos
  refine ⟨by linarith,?_,?_⟩
  · rw [show 2*(D/8) = D/4 by ring]
    exact analyticOnNhd_id.sub (h.analytic _ ht)
  intro z hz
  rw [show 2*(D/8) = D/4 by ring] at hz
  rw [dist_eq_norm,show z-F t z- -2*D = -(F t z-(z+2*D)) by ring,norm_neg]
  linarith [h.close t ht z hz]

theorem Estimate.interior (h : Estimate D J F) (ht : t ∈ J) (hs : s ∈ disc D) (he : F t s = 0) :
    ‖s+2*D‖ ≤ D/1024 := by simpa only [he,zero_sub,norm_neg] using h.close t ht s hs

theorem Estimate.solves (h : Estimate D J F) (ht : t ∈ J) :
    ∃! s, s ∈ disc D ∧ F t s = 0 := by
  obtain ⟨s,⟨hs,he⟩,hu⟩ := (h.small ht).fixed
  have hd := h.pos
  refine ⟨s,⟨closedBall_subset_closedBall (by linarith) hs,by simpa using he⟩,?_⟩
  rintro w ⟨hw,hf⟩
  refine hu w ⟨?_,by simp [hf]⟩
  rw [mem_closedBall,dist_eq_norm,neg_mul,sub_neg_eq_add]
  linarith [h.interior ht hw hf]

end LeanLibrary.FlightSelection
