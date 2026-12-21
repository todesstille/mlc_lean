module

public import LeanLibrary.ComplexDynamics.ContinuousZeroTurns.Branch

/-! ContinuousZeroTurns — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ContinuousZeroTurns

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

theorem real_step (h : Data a G σ b C t) (r : LogRay a G F) (hx : 0 ≤ X) :
    (F (X+1)).im - (F X).im = -arg (factor a (ray G (X+1))) := by
  have he := congrArg Complex.im (continuous_step h r hx)
  rw [sub_im,log_im] at he
  linarith

theorem travel (h : Data a G σ b C t) (r : LogRay a G F) (hx : 0 ≤ X) (n : ℕ) :
    (F (X+n)).im - (F X).im =
    phase a (fun i : ℕ => ray G (X+i)) n - phase a (fun i : ℕ => ray G (X+i)) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [next_phase,Nat.cast_succ,← add_assoc]
    linarith [real_step h r (show 0 ≤ X+n by positivity)]

theorem speed (h : Data a G σ b C t) (r : LogRay a G F) (hx : 0 ≤ X) (n : ℕ) :
    n*(t*σ) ≤ (F (X+n)).im-(F X).im ∧ (F (X+n)).im-(F X).im ≤ n*(17*σ) := by
  rw [travel h r hx]
  have hi := advance h.win (sample h hx)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    constructor <;> linarith [(hi n).1,(hi n).2,ih.1,ih.2]

theorem loop (h : Data a G σ b C t) (r : LogRay a G F) (hx : 0 ≤ X) :
    ∃ n : ℕ, 2*Real.pi ≤ (F (X+(n+1:ℕ))).im-(F X).im ∧
      (F (X+n)).im-(F X).im < 2*Real.pi ∧
      (F (X+(n+1:ℕ))).im-(F X).im ≤ 2*Real.pi+17*σ ∧ (n+1:ℕ)*σ ≤ 16/t+1 ∧
      ‖imageRay a G (X+(n+1:ℕ))-imageRay a G X‖ ≤ fee radius C t*σ := by
  obtain ⟨n,h₀,h₁,h₂,h₃,h₄⟩ := turn_chord h hx
  refine ⟨n,?_,?_,?_,h₃,?_⟩
  · rw [travel h r hx]; linarith
  · rw [travel h r hx]; linarith
  · rw [travel h r hx]; linarith
  simpa only [imageRay,Nat.cast_zero,add_zero] using h₄

end LeanLibrary.ContinuousZeroTurns
