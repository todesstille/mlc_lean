module

public import LeanLibrary.ComplexDynamics.MarkContinuation.Result

/-! Physical chord estimates in the full primary disk of a high signed word. -/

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

/-- Control relative to the actual first rotation, including long blocks. -/
def patch (α : ℚ) (δ : ℝ) :=
  {z : ℂ | z ∈ ball 0 (targetR δ) ∧ ‖z-(α:ℂ)‖ ≤ ‖(α:ℂ)‖/50}

theorem rational_lower (hα : 1 < α.den) : 1/(α.den:ℝ) ≤ ‖(α:ℂ)‖ := by
  have hn : α.num ≠ 0 := Rat.num_ne_zero.mpr (by rintro rfl;simp at hα)
  have he : (1:ℝ) ≤ |(α.num:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |α.num| from Int.one_le_abs hn)
  rw [Complex.norm_ratCast,Rat.cast_def,abs_div,abs_of_nonneg
    (by positivity : 0 ≤ (α.den:ℝ))]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem first_block_near (hd : δ ≤ 1/100) (hu : u ∈ ball 0 δ)
    (hv : Valid L) (hh : 1 < (ratio L).den) :
    ‖fractions L u - (ratio L:ℂ)‖ ≤ ‖(ratio L:ℂ)‖/50 := by
  have hm := mem_ball_zero_iff.mp hu
  have hx := mem_closedBall_zero_iff.mpr (hm.le.trans hd)
  have hy : (0:ℂ) ∈ closedBall 0 (1/100) := mem_closedBall_self (by norm_num)
  have hb := (distortion hv (by norm_num : (1:ℝ)/100 < 1) hx hy).1
  rw [sub_zero,BlockFraction.center] at hb
  let q := ((ratio L).den:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast hh.le
  have hp : 0 < q := by linarith
  have hs : ‖fractions L u - (ratio L:ℂ)‖ ≤ 1/q/50 := by
    let x := ‖fractions L u - (ratio L:ℂ)‖
    have hc : x*q^2*(1-1/100)^2 ≤ ‖u‖ := hb
    have ht : 0 ≤ x := norm_nonneg _
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<50)).mpr
    apply (le_div_iff₀ hp).mpr
    change x*50*q ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left (show q ≤ q^2 by nlinarith) ht]
  exact hs.trans (div_le_div_of_nonneg_right (rational_lower hh) (by norm_num))

theorem tower_patch (h : Tower H θ w D δ n) (hw : Blocks K θ w n)
    (e : RotationTree.Setup C l μ δ K) (hi : 0 < i) (hin : i ≤ n)
    (hu : u ∈ ball 0 (targetR δ)) : D i u ∈ patch (θ 0) δ := by
  induction i, hi using Nat.le_induction generalizing u with
  | base =>
    obtain ⟨b,g,hg,ht,he⟩ := (h.next 0 (by omega)).inverse
    have hx := hw.valid e.large (show 0 < n by omega)
    have hq : 1 < (ratio (w 0)).den := by
      cases hl : w 0 with
      | nil => exact ((hw _ (by omega : 0 < n)).1 hl).elim
      | cons m L => exact order (hl ▸ hx)
    rw [he,h.first,comp_apply,id_eq,← (hw 0 (by omega)).2.2]
    exact ⟨ht.inside hu,first_block_near e.regime.1.small ((inverse_data hg).1 hu) hx hq⟩
  | succ i _ ih =>
    obtain ⟨b,g,hg,ht,he⟩ := (h.next i (by omega)).inverse
    rw [he,comp_apply]
    exact ih (by omega) (ht.inside hu)

end LeanLibrary.FirstDiskChord
