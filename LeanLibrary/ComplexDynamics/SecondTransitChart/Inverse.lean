module

public import LeanLibrary.ComplexDynamics.SecondTransitChart.Chart

/-! SecondTransitChart — Inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondTransitChart

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

open LeanLibrary.ReciprocalFlight LeanLibrary.RepellingFatou
open LeanLibrary.FlightSelection LeanLibrary.MovingFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.InouShishikuraDomain LeanLibrary.RootPetal
variable {e u : ℂ} {n N : ℕ} {ρ : ℝ} {G : ℂ → ℂ → ℂ} {Y : ℂ → ℝ → ℂ} {X : ℂ → ℂ}

open LeanLibrary.ReturningHalfPlane
variable {J : Set ℝ} {l r : ℝ} {w : ℂ}

open LeanLibrary.MovingPhase
variable {P F H : ℂ → ℂ}

def inner (D : ℝ) := closedBall (-2*(D:ℂ)) (D/8)

theorem Chart.small (h : Chart D P) (hF : AnalyticOnNhd ℂ F (disc D))
    (hf : ∀ s ∈ disc D, ‖F s‖ ≤ D/32) :
    MovingPhase.Small (fun x => x-P x+F x) (-2*(D:ℂ)) (D/8) := by
  have hd := h.pos
  refine ⟨by positivity,?_,?_⟩
  · rw [show 2*(D/8)=D/4 by ring]
    exact (analyticOnNhd_id.sub h.analytic).add hF
  intro s hs
  rw [show 2*(D/8)=D/4 by ring] at hs
  rw [dist_eq_norm,show s-P s+F s- -2*D = F s-(P s-(s+2*D)) by ring]
  exact (norm_sub_le_of_le (hf s hs) (h.close s hs)).trans (by linarith)

theorem Chart.solve (h : Chart D P) (hF : AnalyticOnNhd ℂ F (disc D))
    (hf : ∀ s ∈ disc D, ‖F s‖ ≤ D/32) :
    ∃! s, s ∈ disc D ∧ P s = F s := by
  obtain ⟨x,⟨hx,he⟩,hu⟩ := (h.small hF hf).fixed
  have hd := h.pos
  refine ⟨x,⟨closedBall_subset_closedBall (by linarith) hx,by linear_combination -he⟩,?_⟩
  rintro s ⟨hs,he'⟩
  refine hu s ⟨?_,by rw [he',sub_add_cancel]⟩
  have hh := h.close s hs
  rw [he'] at hh
  rw [mem_closedBall,dist_eq_norm,neg_mul,sub_neg_eq_add]
  have hb := norm_le_norm_sub_add (s+2*D) (F s)
  rw [norm_sub_rev] at hb
  linarith [hf _ hs]

theorem Chart.cover (h : Chart D P) :
    closedBall 0 (D/32) ⊆ P '' inner D := by
  intro u hu
  obtain ⟨x,⟨hx,he⟩,_⟩ := (h.small (F := fun _ => u) analyticOnNhd_const
    (fun _ _ => mem_closedBall_zero_iff.mp hu)).fixed
  exact ⟨x,hx,by linear_combination -he⟩

theorem Chart.derivative (h : Chart D P) (hs : s ∈ inner D) :
    ‖1-deriv P s‖ ≤ 1/128 := by
  have hd := h.pos
  have hr : 0 < D/8 := by positivity
  have hb : closedBall s (D/8) ⊆ disc D := by
    intro w hw
    exact mem_closedBall.mpr (by linarith [dist_triangle w s (-2*(D:ℂ)),
                                     mem_closedBall.mp hw,mem_closedBall.mp hs])
  let g := fun x => x+2*(D:ℂ)-P x
  have hg : DifferentiableOn ℂ g (disc D) :=
    (differentiableOn_id.add_const _).sub h.analytic.differentiableOn
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball hb) (C := D/1024) (fun w hw => by
      unfold g;rw [norm_sub_rev];exact h.close _ (hb (sphere_subset_closedBall hw)))
  have he : deriv g s = 1-deriv P s :=
    (((hasDerivAt_id' s).add_const (2*(D:ℂ))).sub
      (h.analytic _ (hb (mem_closedBall_self hr.le))).differentiableAt.hasDerivAt).deriv
  rw [he] at hh
  exact hh.trans (by field_simp;norm_num)

end LeanLibrary.SecondTransitChart
