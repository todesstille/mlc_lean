module

public import LeanLibrary.ComplexDynamics.ReadingPhysicalMarks.Roots

/-! ReadingPhysicalMarks — Localization. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReadingPhysicalMarks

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

open LeanLibrary.FirstDiskChord LeanLibrary.RotationSheets LeanLibrary.SchlichtDiskBounds
open LeanLibrary.FixedCopyStart LeanLibrary.MarkContinuation LeanLibrary.ParentLogExpansion
variable {x : ℂ} {α : ℚ}

open LeanLibrary.MultiplierScales

def threshold (δ : ℝ) := ‖kappa‖*(targetR δ/8)

theorem threshold_limits (e : RotationTree.Setup C l μ δ K) :
    0 < threshold δ ∧ threshold δ ≤ cutoff δ ∧ threshold δ ≤ 1 := by
  have hp := target_pos e.regime.1.pos
  have hk := kappa_pos
  have hl : threshold δ ≤ cutoff δ := by
    unfold threshold cutoff
    nlinarith
  exact ⟨by unfold threshold; positivity,hl,hl.trans (limits e).2.1⟩

/-- Uniform reading relative to every point in the reduced chart. -/
theorem read_against (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hi : 0 < i) (hij : i ≤ j) (hj : j < n)
    (hs : radius S i j ≤ threshold δ) (hz : z ∈ levelLocus S j)
    (hx : ‖x‖ ≤ targetR δ/8) :
    let a := scale D i * ‖log (levelMultiplier S i z) - kappa*x‖
    a / (68*‖kappa‖) ≤ dist z (chart D i x) ∧
      dist z (chart D i x) ≤ 68*a/‖kappa‖ := by
  let u := coordinate S i z
  have hu : ‖u‖ ≤ targetR δ/8 := by
    unfold u
    rw [coordinate,norm_div,div_le_iff₀ kappa_pos,mul_comm]
    exact (point_le h.2 hij hz).trans hs
  have he : chart D i u = z := (d.nested e hw hj).parameter h.2 hij
    (below e.regime.1.pos (hs.trans (threshold_limits e).2.1)) hz
  have hh := two_points h d hw e hi (hij.trans hj.le) hu hx
  rw [he,← dist_eq_norm z] at hh
  have hl : log (levelMultiplier S i z) = kappa*u := (kappa_coord S i z).symm
  dsimp only
  rw [hl,← mul_sub,norm_mul]
  have hk := kappa_pos
  constructor
  · exact Eq.trans_le (by field_simp) hh.1
  · exact hh.2.trans_eq (by field_simp)

theorem both_roots (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hij : i+1 ≤ j) (hj : j < n)
    (hs : radius S (i+1) j ≤ threshold δ) (hz : z ∈ levelLocus S j)
    (ha : ‖(θ (i+1):ℂ)‖ ≤ targetR δ/8) :
    let L := log (levelMultiplier S (i+1) z)
    dist z (r i) ≤ 68*scale D (i+1)*‖L‖ ∧
    dist z (r (i+1)) ≤ 68*scale D (i+1)*‖L-turnLog (θ (i+1))‖ := by
  have hp := target_pos e.regime.1.pos
  have hh {x : ℂ} := read_against (x:=x) h d hw e S (Nat.succ_pos i) hij hj hs hz
  have hl := (hh (show ‖(0:ℂ)‖ ≤ targetR δ/8 by rw [norm_zero]; positivity)).2
  have hu := (hh ha).2
  rw [at_root h d hw e S (by omega),mul_zero,sub_zero] at hl
  rw [at_next_root h d hw e S (by omega)] at hu
  have hk : 1 ≤ ‖kappa‖ := by rw [kappa_length]; linarith [Real.pi_gt_three]
  have hb (v : ℂ) : 68*(scale D (i+1)*‖v‖)/‖kappa‖ ≤ 68*scale D (i+1)*‖v‖ := by
    rw [← mul_assoc]
    exact div_le_self (by unfold MultiplierScales.scale;positivity) hk
  exact ⟨hl.trans (hb _),hu.trans (hb _)⟩

end LeanLibrary.ReadingPhysicalMarks
