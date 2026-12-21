module

public import LeanLibrary.ComplexDynamics.ZeroRayBarrier.Horizontal

/-! ZeroRayBarrier — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ZeroRayBarrier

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

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

def spread (C t K : ℝ) := 2*SlowExternalDisk.speed C t*K

def barrier (b C t K : ℝ) := width b C t (spread C t K)

/-- Bound on an excursion ending outside the strip of depths.
Only the product of σ with the log-height length has to be bounded. -/
theorem block (h : Data a G σ b C t) (p : Arc a G u d x y)
    (hk : σ*(y-x) ≤ K) (hend : 1-‖curve a G u y‖ ≤ 2*σ) :
    1-‖curve a G u x‖ < barrier b C t K * σ := by
  by_contra! hstart
  have hs := h.win.shape.pos
  have ht := h.win.speed
  have hC := pos_of_mul_pos_left (h.win.shape.up.trans_le h.win.high) (pow_nonneg hs.le _)
  have hr := h.win.radius
  have he : 0 ≤ SlowExternalDisk.speed C t := by
    unfold SlowExternalDisk.speed cost fee; positivity
  obtain ⟨B,hB,hb,hv⟩ := oscillation h p
  have h₀ : 0 ≤ K := (mul_nonneg hs.le (sub_nonneg.mpr p.le)).trans hk
  have hw (s) (hi : s ∈ Icc x y) : |(B s).im-(B x).im| ≤ spread C t K := by
    refine (hv s hi).trans ?_
    unfold spread
    linarith [mul_le_mul_of_nonneg_left hk he]
  obtain ⟨F,hF⟩ := exists_log h
  obtain ⟨X,_,Y,hy,hd,hq⟩ := horizontal h hF (show 0 ≤ spread C t K by unfold spread; positivity)
  have hm (s) (hi : s ∈ Icc X Y) :
      1-‖exp (B y)‖ < 1-‖exp (F s)‖ ∧ 1-‖exp (F s)‖ < 1-‖exp (B x)‖ := by
    rw [hb _ (right_mem_Icc.mpr p.le),hb _ (left_mem_Icc.mpr p.le),hF.eq]
    exact ⟨hend.trans_lt (hq s hi).1,(hq s hi).2.trans_le hstart⟩
  obtain ⟨s,_,l,hl,hi⟩ := meet hF.cont hB hy p.le hd hw hm
  rw [hF.eq,hb _ hl] at hi
  exact distinct h p hl s hi

end LeanLibrary.ZeroRayBarrier
