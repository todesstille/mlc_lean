module

public import LeanLibrary.ComplexDynamics.RotationTree.Bounds

/-! One scale factor for a complete continued fraction, independent of digit count. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationTree

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

structure Setup (C : ℝ) (l : ℕ) (μ r K : ℝ) : Prop where
  regime : Regime C l μ r K
  large : 2 ≤ K
  fits : 1+1/targetR r ≤ K

theorem setup : ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ, ∃ r K, Setup C l μ r K := by
  obtain ⟨C,hC,h⟩ := regimes
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro μ
  obtain ⟨r,K,d⟩ := hl μ
  let k := max 2 (1+1/targetR r)
  exact ⟨r,max K k,d.increase (le_max_left ..),
    (le_max_left ..).trans (le_max_right K k),(le_max_right ..).trans (le_max_right K k)⟩

def Bounds (P : ℂ → ℂ) (R : ℝ) (p n : ℕ) :=
  ∀ x ∈ ball (0:ℂ) R, ∀ y ∈ ball (0:ℂ) R,
    ‖P x-P y‖ * (p:ℝ)^2 ≤ 2^n * ‖x-y‖ ∧ ‖x-y‖ ≤ 2^n * (‖P x-P y‖ * (p:ℝ)^2)

theorem compose_bounds {R : ℝ} (h : Bounds P R p n) (hm : MapsTo f (ball 0 R) (ball 0 R))
    (hf : Bounds f R q 1) : Bounds (P ∘ f) R (p*q) (n+1) := by
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := h _ (hm hx) _ (hm hy)
  obtain ⟨h₃,h₄⟩ := hf _ hx _ hy
  rw [pow_one] at h₃ h₄
  simp only [comp_apply,Nat.cast_mul]
  rw [pow_succ (2:ℝ) n]
  constructor
  · calc
      _ = ‖P (f x)-P (f y)‖ * (p:ℝ)^2 * (q:ℝ)^2 := by ring
      _ ≤ 2^n * ‖f x-f y‖ * (q:ℝ)^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ = 2^n * (‖f x-f y‖ * (q:ℝ)^2) := by ring
      _ ≤ 2^n * (2 * ‖x-y‖) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  calc
    _ ≤ _ := h₄
    _ ≤ 2 * (2^n * (‖P (f x)-P (f y)‖ * (p:ℝ)^2) * (q:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem extend_bounds (b₀ : Setup C l μ r K) (h : Bounds P (targetR r) p n)
    (hw : LargeList K (m::L)) (d : Model F Ω r (P ∘ fractions (m::L))) :
    Bounds (gamma F r (P ∘ fractions (m::L))) (targetR r)
      (p * (ratio (m::L)).den) (n+1) := by
  obtain ⟨he,_⟩ := small_first b₀.large (target_pos d.angles.pos) b₀.fits hw
  have hm : MapsTo (BlockMap F r (m::L)) (ball 0 (targetR r)) (ball 0 (targetR r)) :=
    fun _ hx => fraction_range b₀.large (target_pos d.angles.pos) b₀.fits hw
      (ball_subset_ball (by linarith [d.angles.small] : r ≤ 1) ((inverse_data d.inverse).1 hx))
  apply compose_bounds h hm
  intro x hx y hy
  rw [pow_one]
  exact block_bounds d he hx hy

end LeanLibrary.RotationTree
