module

public import LeanLibrary.ComplexDynamics.TraceBarrier.Quadrants

/-! The test holds at the base point of a crosscut. -/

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

/-- The trace need not be simple or even locally connected. -/
structure Barrier (S : Set ℂ) (a u v : ℂ) : Prop where
  compact : IsCompact S
  connected : IsPreconnected S
  left : u ∈ S
  right : v ∈ S
  left_im : u.im = a.im
  right_im : v.im = a.im
  left_re : u.re < a.re
  right_re : a.re < v.re
  below : ∀ z ∈ S, z.im ≤ a.im
  avoids : a ∉ S

def Crossed (S : Set ℂ) (u v x : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g S ∧ (∀ z ∈ S, g z ^ 2 = z-x) ∧
    side (g u) < 0 ∧ 0 < side (g v)

def tilted (w : ℂ) := (w*I/2).sqrt * (1-I)

theorem tilted_sq (w : ℂ) : tilted w ^ 2 = w := by
  rw [tilted,mul_pow,Complex.sq_sqrt]
  linear_combination (norm := ring_nf) (w*I/2-w) * Complex.I_sq

theorem tilted_side (hi : w.im ≤ 0) (hn : w ≠ 0) :
    (tilted w).im < (tilted w).re := by
  have hp := sqrt_right (w := w*I/2) (by simp;linarith) (by simp [hn])
  unfold tilted
  rw [mul_re,mul_im]
  simp only [sub_re,sub_im,one_re,one_im,I_re,I_im]
  linarith

theorem Barrier.start (h : Barrier S a u v) : Crossed S u v a := by
  refine ⟨fun z => tilted (z-a),?_,fun z _ => tilted_sq _,?_,?_⟩
  · intro z hz
    have hc : ContinuousAt (fun z : ℂ => (z-a)*I/2) z := by fun_prop
    have hs := (Complex.continuousAt_sqrt
      (z := (z-a)*I/2) (Or.inl (by simp;linarith [h.below z hz]))).comp (f := fun z : ℂ => (z-a)*I/2) hc
    exact (hs.mul (continuousAt_const (y := 1-I))).continuousWithinAt
  · have hs := tilted_side (w := u-a) (by simp [h.left_im]) (sub_ne_zero.mpr
      (fun he => h.avoids (he ▸ h.left)))
    have hr := congrArg Complex.re (tilted_sq (u-a))
    rw [sq,mul_re,sub_re] at hr
    unfold side
    nlinarith [h.left_re]
  · have hs := tilted_side (w := v-a) (by simp [h.right_im]) (sub_ne_zero.mpr
      (fun he => h.avoids (he ▸ h.right)))
    have hr := congrArg Complex.re (tilted_sq (v-a))
    rw [sq,mul_re,sub_re] at hr
    unfold side
    nlinarith [h.right_re]

end LeanLibrary.TraceBarrier
