module

public import LeanLibrary.ComplexDynamics.HighTypeLimb.Result

/-! A square-root test for separation by a continuum in the lower half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TraceBarrier

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- First/third quadrant test, including their two bounding axes. -/
def side (w : ℂ) : ℝ := w.re + w.im

theorem square_quadrants (hp : 0 ≤ (w^2).im) :
    (0 ≤ w.re ∧ 0 ≤ w.im) ∨ (w.re ≤ 0 ∧ w.im ≤ 0) := by
  rw [sq,mul_im] at hp
  exact mul_nonneg_iff.mp (by nlinarith : 0 ≤ w.re * w.im)

theorem side_pos (hp : 0 ≤ (w^2).im) (hs : 0 < side w) : 0 ≤ w.re ∧ 0 ≤ w.im := by
  rcases square_quadrants hp with h|⟨h,h'⟩
  · exact h
  · unfold side at hs; linarith

theorem side_neg (hp : 0 ≤ (w^2).im) (hs : side w < 0) : w.re ≤ 0 ∧ w.im ≤ 0 := by
  rcases square_quadrants hp with ⟨h,h'⟩|h
  · unfold side at hs; linarith
  · exact h

theorem dot_pos (hp : 0 < (v / w).re) : 0 < v.re*w.re + v.im*w.im := by
  rw [div_re,← add_div] at hp
  exact (div_pos_iff.mp hp).elim And.left (fun h => False.elim
    ((normSq_nonneg w).not_gt h.2))

theorem quadrant_same (hp : 0 < (v / w).re) (hv : 0 ≤ (v^2).im) (hw : 0 ≤ (w^2).im) :
    (side w < 0 → side v < 0) ∧ (0 < side w → 0 < side v) := by
  have hd := dot_pos hp
  constructor
  · intro hn
    obtain ⟨h₁,h₂⟩ := side_neg hw hn
    rcases square_quadrants hv with ⟨h,h'⟩|⟨h,h'⟩
    · exact False.elim (hd.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h h₁)
        (mul_nonpos_of_nonneg_of_nonpos h' h₂)))
    · unfold side
      by_contra! h''
      rw [show v.re = 0 by linarith,show v.im = 0 by linarith] at hd
      simp at hd
  · intro hn
    obtain ⟨h₁,h₂⟩ := side_pos hw hn
    rcases square_quadrants hv with ⟨h,h'⟩|⟨h,h'⟩
    · unfold side
      by_contra! h''
      rw [show v.re = 0 by linarith,show v.im = 0 by linarith] at hd
      simp at hd
    · exact False.elim (hd.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h h₁)
        (mul_nonpos_of_nonpos_of_nonneg h' h₂)))

theorem sqrt_right (h : 0 ≤ w.re) (hn : w ≠ 0) : 0 < w.sqrt.re := by
  have hh := sqrt_re_nonneg w
  by_contra! he
  have hr := congrArg Complex.re (Complex.sq_sqrt w)
  rw [sq,mul_re,le_antisymm he hh] at hr
  have hi : w.sqrt.im = 0 := by nlinarith
  have hz : w.sqrt = 0 := Complex.ext (le_antisymm he hh) hi
  apply hn
  rw [← Complex.sq_sqrt w,hz];simp

end LeanLibrary.TraceBarrier
