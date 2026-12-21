module

public import LeanLibrary.ComplexDynamics.SignedPhaseGeometry.Prefix

/-! SignedPhaseGeometry — Orientation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedPhaseGeometry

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


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

open LeanLibrary.FirstPhaseGeometry

open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnLocus LeanLibrary.FixedCopyStart
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.SatelliteNesting
variable {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ}
variable {T : ∀ i, LevelSector (chainPeriod θ) H θ r i} {j : ℕ}

def face (α : ℚ) (z : ℂ) := if α.num = 1 then z else conj z

theorem face_mem (α : ℚ) (hc : c ∈ mandelbrotSet) : face α c ∈ mandelbrotSet := by
  unfold face;split
  · exact hc
  exact SignedPrimarySize.in_mirror hc

theorem face_param (α : ℚ) (a : ℂ) : param (face α a) = face α (param a) := by
  unfold face param;split <;> simp

theorem face_mul (α : ℚ) (hm : exp M = 2*(1-a)) : exp (face α M) = 2*(1-face α a) := by
  unfold face;split
  · exact hm
  rw [exp_conj,hm]; simp [map_ofNat]

theorem face_error (hs : α.num = 1 ∨ α.num = -1) (M : ℂ) :
    ‖face α M - turnLog |α|‖ = ‖M-turnLog α‖ := by
  have he := signed_angle hs
  rw [← Rat.cast_abs] at he
  have hh : (α:ℝ) = (α.num:ℝ)/α.den := Rat.cast_def _
  unfold face
  split
  next h =>
    have hu : |α| = α := by apply Rat.cast_injective (α := ℝ);rw [he,hh,h];simp
    rw [hu]
  next h =>
    have hl := hs.resolve_left h
    have hu : |α| = -α := by apply Rat.cast_injective (α := ℝ);rw [he,Rat.cast_neg,hh,hl];simp;ring
    rw [hu,show turnLog (-α) = conj (turnLog α) by simp [turnLog,map_ofNat],
      ← map_sub,norm_conj]

structure Geometry (a c : ℂ) (P Q : ℝ) : Prop where
  parameter : param a = c
  size : Measure a P
  error : |a.re-1/2-Real.pi^2/P^2| ≤ 32/Q/P^2+128/P^4
  actual : Data a (seriesAt (param a)) (-a.im) (1/5) 34 FirstPhaseGeometry.speed

theorem of_error (hp : FirstPhaseGeometry.threshold ≤ (α.den:ℝ)) (hq : 32 ≤ Q)
    (hs : α.num=1 ∨ α.num= -1) (hc : param a = c) (hm : c ∈ mandelbrotSet)
    (he : exp M = 2*(1-a)) (hd : ‖M-turnLog α‖ ≤ 32/Q/(α.den:ℝ)^2) :
    Geometry (face α a) (face α c) α.den Q := by
  have hp' : (8:ℝ) ≤ α.den := by linarith [FirstPhaseGeometry.large]
  have h₁ := signed_angle hs
  rw [← Rat.cast_abs] at h₁
  have hh : ‖face α M-turnLog |α|‖ ≤ 1/(α.den:ℝ)^2 := by
    rw [face_error hs]
    exact hd.trans (div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < Q)).mpr
      (by linarith)) (sq_nonneg _))
  have hi := measure hp' h₁ hh (face_mul α he)
  have he' : param (face α a) = face α c := by rw [face_param,hc]
  refine ⟨he',hi,?_,data hi hp (he'.symm ▸ face_mem α hm)⟩
  have hx := real_error hp' h₁ hh (face_mul α he)
  rw [face_error hs] at hx
  exact hx.trans (add_le_add_left hd _)

end LeanLibrary.SignedPhaseGeometry
