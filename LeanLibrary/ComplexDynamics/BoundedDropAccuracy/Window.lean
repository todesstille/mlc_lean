module

public import LeanLibrary.ComplexDynamics.BoundedDropAccuracy.Move

/-! BoundedDropAccuracy — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropAccuracy

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

open LeanLibrary.BoundedDropMass

/-- The window length is m+1. A fixed bound on drops suffices to
charge (m+1) times its first logarithm to the full word. -/
theorem first_charge (hq : ∀ i, 1 ≤ q i) (hD : 1 ≤ D)
    (h : Drops q D (n+1)) (he : b+m = n) :
    Real.log (q b) ≤ mass q (n+1) / ((m:ℝ)+1) + Real.log D := by
  have hh (i : ℕ) (hi : i ∈ Finset.Ico b (n+1)) :
      Real.log (q b)-Real.log D ≤ Real.log (q i) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    have hg := Real.log_le_log (zero_lt_one.trans_le (hq b)) (h _ _ hl hu)
    rw [Real.log_mul (zero_lt_one.trans_le hD).ne' (zero_lt_one.trans_le (hq i)).ne'] at hg
    linarith
  have hs := Finset.sum_le_sum hh
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,show n+1-b=m+1 by omega,
    Nat.cast_add,Nat.cast_one,Finset.sum_Ico_eq_sub _ (by omega)] at hs
  change _ ≤ mass q (n+1)-mass q b at hs
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith [mass_nonneg hq b]

def fixedFee (A : System) (D κ G M : ℝ) :=
  |Real.log (A.R/544)| + |max (Real.log M) (Real.log (136*(2/κ))+3*Real.log G)|
    + 11*Real.log D

theorem window (g : Inputs A d B) (h : Valid A P n) (e : Estimates P.sectors n s A.R A.E A.t)
    (z : Terminal A P n d i T κ K α ρ C) (hd : 1 ≤ d) (hp : 0 < κ) (hk : 1 ≤ K)
    (hl : 0 ≤ ρ) (hr : ρ < 1) (hD : 1 ≤ D) (hdrop : Drops P.q D (n+1))
    (hj : Jump A Q G m Z M) (he : b+m = n) (hq : High Q P.angle n)
    (hz : High Z (P.drop b).angle m) (hm : 0 < M) (hg : 0 < G) :
    |Real.log (diam (levelLocus P.sectors n) / s (n+1))| ≤
      (slope A D ρ K κ + 3)*((n:ℝ)+1) + fixedFee A D κ G M +
        (9/2)/((m:ℝ)+1) * mass P.q (n+1) := by
  have hc := first_charge P.q_one hD hdrop he
  have hf := move g h e z hd hp hk hl hr hD hdrop hj he hq hz hm hg
  have hw := Real.log_nonneg hD
  have hx := slope_pos A hD hk hp ρ
  have hh := mass_nonneg P.q_one (n+1)
  have heq : (9/2)/((m:ℝ)+1) * mass P.q (n+1) =
      (9/2)*(mass P.q (n+1)/((m:ℝ)+1)) := by ring
  let yy := max (Real.log M) (Real.log (136*(2/κ))+3*Real.log G)
  have h1 := le_abs_self yy
  have h2 := abs_nonneg yy
  unfold yy at h1 h2
  rw [abs_le]
  unfold fixedFee
  constructor
  · have hh' : 0 ≤ (slope A D ρ K κ + 3)*((n:ℝ)+1) +
        (9/2)/((m:ℝ)+1) * mass P.q (n+1) := by positivity
    linarith [neg_le_abs (Real.log (A.R/544)),relative_lower e le_rfl]
  · rw [heq]
    linarith [abs_nonneg (Real.log (A.R/544))]

end LeanLibrary.BoundedDropAccuracy
