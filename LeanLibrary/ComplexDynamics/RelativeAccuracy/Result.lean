module

public import LeanLibrary.ComplexDynamics.RelativeAccuracy.Normalize

/-! RelativeAccuracy — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RelativeAccuracy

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

open LeanLibrary.PhysicalCriterion

open LeanLibrary.TransferLoss

variable {T κ K : ℝ} {q : ℕ → ℝ} {v y : ℕ → ℕ → ℝ} {l m N : ℕ}

open LeanLibrary.TruncatedMarks

variable {u : ℕ} {α : ℝ}

open LeanLibrary.LevelDebits

variable {f : ℕ → ℝ} {D c ρ L : ℝ} {F : Finset ℕ}

open LeanLibrary.DropPredecessors

open scoped Classical

open LeanLibrary.DropCover

open LeanLibrary.DropMass

variable {s : ℕ → ℝ} {a : ℝ}

open LeanLibrary.CopyLogScale

open LeanLibrary.LastBlockJump

open LeanLibrary.UniformCopyRate

def Accuracy (A : System) (d : ℕ) (Q M L ρ : ℝ) :=
  ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n → d < n →
    ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
      -M ≤ Real.log (diam (levelLocus P.sectors n) / s (n+1)) ∧
      Real.log (diam (levelLocus P.sectors n) / s (n+1)) ≤ M * remainder P.q L ρ n

/-- Part II, Theorem B. In particular α=3/4 and ρ=7/8 give the stated
local quantity Δ with window coefficient 2·4K/(1−ρ). -/
theorem theorem_B (g : Inputs A d B) (hd : 1 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < ρ) (hr' : ρ < 1)
    (losses : LossBounds d Q T κ K C α) :
    ∃ Q' M : ℝ, 4 ≤ Q' ∧ 0 < M ∧ Accuracy A d Q' M (span (4*K) ρ) ρ := by
  obtain ⟨q,hq,hw⟩ := prepare g hd ht hp hl ha hr hr' losses
  have hk := zero_le_one.trans losses.k
  refine ⟨q,constant A κ K,hq,(constant_bounds A hp hk).1,?_⟩
  intro P n hs hz hn
  have h := hw hs hz
  obtain ⟨i,l⟩ := h.location hn
  obtain ⟨s,e⟩ := A.estimates h.valid.1 h.valid.2
  exact ⟨s,e,normalize l hd hp hk e⟩

theorem Accuracy.error {M : ℝ} (g : Accuracy A d Q M L ρ) (hm : 0 < M)
    (hs : Signed P.angle n) (hq : High Q P.angle n) (hn : d < n) :
    |Real.log (diam (levelLocus P.sectors n)) + 2*mass P.q (n+1)| ≤
      M * remainder P.q L ρ n + Real.log 35 + 32/A.R * ((n:ℝ)+1) + Real.log (P.q 0) := by
  obtain ⟨s,e,hl,hu⟩ := g hs hq hn
  have hh := scale_log e (by omega : 0 < n+1) le_rfl
  have ht : ∑ k ∈ Finset.range (n+1), 1/P.q k ≤ (n:ℝ)+1 := by
    have hc := Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun k => 1/P.q k) 1
      (fun k _ => div_le_self zero_le_one (P.q_one _))
    simpa using hc
  have hc := mul_le_mul_of_nonneg_left ht (div_pos (by norm_num : (0:ℝ)<32) A.disk).le
  have he := le_mul_of_one_le_right hm.le (remainder_one P.q_one L ρ n)
  rw [Real.log_div (diam_pos e le_rfl).ne' (e.positive _ (by omega) le_rfl).ne'] at hl hu
  rw [abs_le] at hh ⊢
  constructor <;> linarith [Real.log_nonneg (P.q_one 0)]

end LeanLibrary.RelativeAccuracy
