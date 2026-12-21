module

public import LeanLibrary.ComplexDynamics.MovingPhase.Regularity

/-! MovingPhase — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingPhase

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.StripCuts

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


open scoped NNReal
variable {X Y : Set ℂ} {d : ℂ → ℂ}

/-- The anchor image may traverse several inverse branches of f. -/
structure Window (f : ℂ → ℂ) (V Y : Set ℂ) (r δ : ℝ) : Prop where
  pos : 0 < r
  lower : 0 < δ
  regular : AnalyticOnNhd ℂ f V
  fits : ∀ a ∈ Y, closedBall a (2*r) ⊆ V
  slope : ∀ a ∈ Y, δ ≤ ‖deriv f a‖
  variation : ∀ a ∈ Y, ∀ z ∈ closedBall a (2*r), ‖deriv f z-deriv f a‖ ≤ δ/8

theorem windows (ho : IsOpen V) (hf : AnalyticOnNhd ℂ f V)
    (hy : IsCompact Y) (hs : Y ⊆ V) (hd : ∀ y ∈ Y, deriv f y ≠ 0)
    (hr : 0 < r) : ∃ t δ : ℝ, t < r ∧ Window f V Y t δ := by
  have hh : ∃ δ > 0, ∀ y ∈ Y, δ ≤ ‖deriv f y‖ := by
    rcases Y.eq_empty_or_nonempty with h|h
    · exact ⟨1,zero_lt_one,by simp [h]⟩
    obtain ⟨y,hz,hu⟩ := hy.exists_isMinOn h (hf.deriv.continuousOn.norm.mono hs)
    exact ⟨_,norm_pos_iff.mpr (hd _ hz),fun z h => hu h⟩
  obtain ⟨δ,hδ,hl⟩ := hh
  obtain ⟨b,hb,hb'⟩ := hy.exists_cthickening_subset_open ho hs
  have hu := (hy.cthickening (r := b)).uniformContinuousOn_of_continuous
    (hf.deriv.continuousOn.mono hb')
  obtain ⟨d,hp,he⟩ := Metric.uniformContinuousOn_iff.mp hu (δ/8) (by positivity)
  let t := min (min b d) r/4
  have ht : 0 < t := by unfold t;positivity
  have hl' : 2*t < min (min b d) r := by unfold t at *;linarith
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hl'
  have hv (a) (ha : a ∈ Y) : closedBall a (2*t) ⊆ cthickening b Y :=
    fun z hz => mem_cthickening_of_dist_le z a b Y ha ((mem_closedBall.mp hz).trans h₁.le)
  exact ⟨t,δ,by linarith,ht,hδ,hf,fun _ ha => (hv _ ha).trans hb',hl,
    fun a ha z hz => by rw [← dist_eq_norm];exact (he z (hv a ha hz) a (self_subset_cthickening _ ha) ((mem_closedBall.mp hz).trans_lt h₂)).le⟩

theorem Window.remainder (h : Window f V Y r δ)
    (ha : a ∈ Y) (hz : z ∈ closedBall a (2*r)) :
    ‖f z - f a - deriv f a * (z-a)‖ ≤ δ*r/4 := by
  let g := fun u => f u - deriv f a * u
  have hd (x) (hx : x ∈ closedBall a (2*r)) : HasDerivAt g (deriv f x-deriv f a) x := by
    have hh := (h.regular _ (h.fits _ ha hx)).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' x).const_mul (deriv f a))
    simpa only [mul_one] using hh
  have hu := (convex_closedBall a (2*r)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => (hd x hx).deriv.symm ▸ h.variation a ha x hx)
    (mem_closedBall_self (by linarith [h.pos])) hz
  rw [show f z - f a - deriv f a * (z-a) = g z-g a by unfold g;ring]
  rw [mem_closedBall,dist_eq_norm] at hz
  exact hu.trans (by nlinarith [h.lower])

end LeanLibrary.MovingPhase
