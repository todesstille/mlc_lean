module

public import LeanLibrary.ComplexDynamics.BlockFraction.Kernel

/-! Exact derivative at the center and two-point distortion without a length loss. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockFraction

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem normal (hw : Valid L) :
    ∃ b : ℂ, ‖b‖ ≤ 1 ∧ ∀ z ∈ ball (0:ℂ) 1,
      fractions L z = offset L + kernel b z/(size L:ℂ)^2 := by
  obtain ⟨b,hb,h⟩ := normal_form hw
  exact ⟨b,by linarith [one_div_pos.mpr (size_pos L)],h⟩

theorem derivative (hw : Valid L) :
    HasDerivAt (fractions L) (((ratio L).den:ℂ)^2)⁻¹ 0 := by
  obtain ⟨b,hb,h⟩ := normal hw
  have hd : HasDerivAt (kernel b) 1 0 := by
    have hh := (hasDerivAt_id' (0:ℂ)).div
      (((hasDerivAt_id' (0:ℂ)).const_mul b).const_sub 1) (by simp)
    simp only [mul_zero,sub_zero,one_mul,zero_mul,one_pow,div_one] at hh
    exact hh
  have he := (hd.div_const ((size L:ℂ)^2)).const_add (offset L)
  rw [one_div] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz using h z hz

theorem difference (hw : Valid L) (hx : x ∈ ball (0:ℂ) 1) (hy : y ∈ ball (0:ℂ) 1) :
    ∃ b : ℂ, ‖b‖ ≤ 1 ∧ fractions L x - fractions L y =
      (x-y) / ((size L:ℂ)^2*(1-b*x)*(1-b*y)) := by
  obtain ⟨b,hb,h⟩ := normal hw
  refine ⟨b,hb,?_⟩
  have hx' := safe hb hx
  have hy' := safe hb hy
  have hn := size_ne L
  rw [h _ hx,h _ hy,add_sub_add_left_eq_sub,kernel,kernel]
  generalize he : 1-b*x = D at hx' ⊢
  generalize hf : 1-b*y = E at hy' ⊢
  field_simp
  rw [← he,← hf]
  ring

theorem distortion (hw : Valid L) (hr : r < 1)
    (hx : x ∈ closedBall (0:ℂ) r) (hy : y ∈ closedBall (0:ℂ) r) :
    let d := ‖fractions L x-fractions L y‖ * (size L:ℝ)^2
    d*(1-r)^2 ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ d*(1+r)^2 := by
  intro d
  obtain ⟨b,hb,he⟩ := difference hw (closedBall_subset_ball hr hx) (closedBall_subset_ball hr hy)
  have hc (z) (hz : z ∈ closedBall (0:ℂ) r) : 1-r ≤ ‖1-b*z‖ ∧ ‖1-b*z‖ ≤ 1+r := by
    have ht : ‖b*z‖ ≤ r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (mem_closedBall_zero_iff.mp hz)
    constructor <;> linarith [norm_one (α := ℂ),norm_sub_norm_le (1:ℂ) (b*z),norm_sub_le (1:ℂ) (b*z)]
  have hn := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (size_ne L))
    (safe hb (closedBall_subset_ball hr hx))) (safe hb (closedBall_subset_ball hr hy))
  have hd := congrArg norm ((eq_div_iff hn).mp he)
  simp only [norm_mul,norm_pow,norm_natCast] at hd
  have he' : d*(‖1-b*x‖*‖1-b*y‖) = ‖x-y‖ := by unfold d;rw [← hd];ring
  have hp : 0 ≤ d := by unfold d;positivity
  rw [← he',sq,sq]
  obtain ⟨hl,hu⟩ := hc x hx
  obtain ⟨hl',hu'⟩ := hc y hy
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_mul hl hl' (by linarith) (norm_nonneg _)) hp
  · exact mul_le_mul_of_nonneg_left (mul_le_mul hu hu' (norm_nonneg _) ((norm_nonneg _).trans hu)) hp

end LeanLibrary.BlockFraction
