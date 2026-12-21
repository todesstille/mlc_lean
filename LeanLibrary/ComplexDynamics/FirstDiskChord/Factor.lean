module

public import LeanLibrary.ComplexDynamics.FirstDiskChord.Patch

/-! FirstDiskChord — Factor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstDiskChord

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.ParentLogExpansion

open LeanLibrary.MarkContinuation

variable {x v a : ℂ} {q : ℝ} {α : ℚ}

theorem difference_small (hd : SmallAngles δ) (hx : x ∈ ball 0 (targetR δ))
    (hy : y ∈ ball 0 (targetR δ)) : ‖x-y‖ < δ := by
  have hh := mem_ball_zero_iff.mp hx
  have hu := mem_ball_zero_iff.mp hy
  unfold targetR scaleR at hh hu
  linarith [norm_sub_le x y,hd.pos]

theorem turn_near (hd : SmallAngles δ) (ha : (α:ℂ) ∈ ball 0 (targetR δ))
    (hx : x ∈ patch α δ) : ‖turn x - turn (α:ℂ)‖ ≤ ‖(α:ℂ)‖/5 := by
  have hh := (LimbTransfer.exp_distance hd (difference_small hd hx.1 ha)).2
  rw [show ‖turn (α:ℂ)‖ = 1 by rw [turn,kappa,norm_exp];simp] at hh
  linarith [hx.2]

theorem other_factor (hd : SmallAngles δ) (ha : (α:ℂ) ∈ ball 0 (targetR δ))
    (hx : x ∈ patch α δ) (hy : y ∈ patch α δ) :
    ‖(α:ℂ)‖ ≤ ‖turn x+turn y-2‖ ∧ ‖turn x+turn y-2‖ ≤ 21*‖(α:ℂ)‖ := by
  have ha' : (α:ℂ) ∈ ball 0 δ := by
    refine ball_subset_ball ?_ ha
    unfold targetR scaleR
    linarith [hd.pos]
  let a := turn (α:ℂ)
  have he : turn x+turn y-2 = (turn x-a+(turn y-a)) + 2*(a-1) := by ring
  have hu : ‖turn x-a+(turn y-a)‖ ≤ 2*‖(α:ℂ)‖/5 := by
    apply (norm_add_le ..).trans
    unfold a
    linarith [turn_near hd ha hx,turn_near hd ha hy]
  have hl := norm_le_norm_sub_add (2*(a-1)) (turn x+turn y-2)
  rw [he,show 2*(a-1)-(turn x-a+(turn y-a)+2*(a-1)) = -(turn x-a+(turn y-a)) by ring,
      norm_neg,norm_mul,Complex.norm_two] at hl
  rw [he]
  have hh : ‖(α:ℂ)‖ ≤ ‖a-1‖ := hd.lower _ ha'
  have hb : ‖a-1‖ ≤ 10*‖(α:ℂ)‖ := hd.upper _ ha'
  refine ⟨by linarith [norm_nonneg (α:ℂ)],(norm_add_le ..).trans ?_⟩
  rw [norm_mul,Complex.norm_two]
  linarith [norm_nonneg (α:ℂ)]

theorem chord (hd : SmallAngles δ) (ha : (α:ℂ) ∈ ball 0 (targetR δ))
    (hx : x ∈ patch α δ) (hy : y ∈ patch α δ) :
    ‖(α:ℂ)‖*‖x-y‖/8 ≤ dist (param x) (param y) ∧
    dist (param x) (param y) ≤ 105*‖(α:ℂ)‖*‖x-y‖ := by
  have he : param x-param y = -(turn x-turn y)*(turn x+turn y-2)/4 := by
    unfold param CardioidPortrait.cardioidParam
    ring
  have hh := mem_ball_zero_iff.mp hy.1
  unfold targetR scaleR at hh
  have hm := hd.upper y (mem_ball_zero_iff.mpr (by linarith [hd.pos]))
  have h₁ : 1/2 ≤ ‖turn y‖ := by
    linarith [norm_sub_norm_le (1:ℂ) (turn y),norm_sub_rev (1:ℂ) (turn y),
      norm_one (α := ℂ),hd.small]
  have h₂ : ‖turn y‖ ≤ 2 := by
    linarith [norm_sub_norm_le (turn y) 1,norm_one (α := ℂ),hd.small]
  obtain ⟨hl,hu⟩ := LimbTransfer.exp_distance hd (difference_small hd hx.1 hy.1)
  obtain ⟨ha',hb⟩ := other_factor hd ha hx hy
  rw [dist_eq_norm,he,norm_div,norm_mul,norm_neg,show ‖(4:ℂ)‖ = 4 by norm_num]
  constructor
  · calc
      _ = ‖x-y‖*(1/2)*‖(α:ℂ)‖/4 := by ring
      _ ≤ ‖x-y‖*‖turn y‖*‖(α:ℂ)‖/4 := by gcongr
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 10*‖x-y‖*‖turn y‖*(21*‖(α:ℂ)‖)/4 := by gcongr
      _ ≤ 10*‖x-y‖*2*(21*‖(α:ℂ)‖)/4 := by gcongr
      _ = _ := by ring

end LeanLibrary.FirstDiskChord
