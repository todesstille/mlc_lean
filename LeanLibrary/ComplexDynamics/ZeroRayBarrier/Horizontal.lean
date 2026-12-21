module

public import LeanLibrary.ComplexDynamics.ZeroRayBarrier.Plot

/-! ZeroRayBarrier — Horizontal. -/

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

def span (b t W : ℝ) := time b t 2 + 2 + (2*W+8)/t
def width (b C t W : ℝ) := 2+(144*(radius+1)+2*C)*(1+span b t W)

theorem horizontal (h : Data a G σ b C t) (r : LogRay a G F) (hw : 0 ≤ W) :
    ∃ X ≥ 0, ∃ Y ≥ X, 2*W+8 ≤ (F Y).im - (F X).im ∧
      ∀ s ∈ Icc X Y, 2*σ < depth a (ray G s) ∧ depth a (ray G s) < width b C t W * σ := by
  let X := (time b t 2+1)/σ
  let n := ⌊(2*W+8)/(t*σ)⌋₊+1
  have hb := h.win.pos
  have ht := h.win.speed
  have hs := h.win.shape.pos
  have hn : (2*W+8)/(t*σ) < n := by unfold n;push_cast;exact Nat.lt_floor_add_one _
  have hx : 0 ≤ X := by unfold X time weight; positivity
  have he : X*σ = time b t 2+1 := div_mul_cancel₀ _ hs.ne'
  have hy : (X+n)*σ ≤ span b t W := by
    have hh : (n:ℝ) ≤ (2*W+8)/(t*σ)+1 := by
      unfold n; push_cast
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    have hu : ((2*W+8)/(t*σ))*σ = (2*W+8)/t := by field_simp
    unfold span
    linarith [mul_le_mul_of_nonneg_right hh hs.le,h.win.shape.small]
  refine ⟨X,hx,X+n,by simp,((div_lt_iff₀ (mul_pos ht hs)).mp hn).le.trans
    (ContinuousZeroTurns.speed h r hx n).1,?_⟩
  intro s hi
  have hv := hx.trans hi.1
  have hh := late h hv (show 2*σ ≤ 1/2 by linarith [h.win.shape.small])
    (he ▸ (mul_le_mul_of_nonneg_right hi.1 hs.le))
  have hk := early h hv ((mul_le_mul_of_nonneg_right hi.2 hs.le).trans hy)
  exact ⟨hh.2,by unfold width;linarith⟩

theorem distinct (h : Data a G σ b C t) (p : Arc a G u d x y)
    (hs : s ∈ Icc x y) (X : ℝ) : imageRay a G X ≠ curve a G u s := by
  have hp := Real.exp_pos s
  have hl := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2)
    (Nat.cast_nonneg d)).trans p.height
  have hf := chart_local h p.deg p.unit p.ne p.cycle hp hl (p.lower _ hs)
  intro he
  exact hf.2 X ⟨_,mem_ball_self hf.1.pos,he.symm⟩

end LeanLibrary.ZeroRayBarrier
