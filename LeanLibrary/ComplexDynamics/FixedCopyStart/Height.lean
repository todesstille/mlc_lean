module

public import LeanLibrary.ComplexDynamics.FirstDiskChord.Result
public import LeanLibrary.ComplexDynamics.PrimaryCascade.Result

/-! Part I, §3.5. A single fixed height input and an absolute starting constant. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedCopyStart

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

open LeanLibrary.FirstDiskChord

open LeanLibrary.FiniteLimbScale LeanLibrary.FixedDepth LeanLibrary.HighTypeLimb
open LeanLibrary.PrimaryCascade

/-- Only the first n+1 entries are restricted. -/
def Signed (θ : ℕ → ℚ) (n : ℕ) :=
  ∀ i ≤ n, (θ i).num = 1 ∨ (θ i).num = -1

def High (Q : ℝ) (θ : ℕ → ℚ) (n : ℕ) :=
  ∀ i ≤ n, Q < ((θ i).den:ℝ)

def Size (n : ℕ) :=
  ∃ Q B : ℝ, 0 < B ∧ ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ},
    FromMain θ (H,r) → Signed θ n → High Q θ n →
    ∀ S : ∀ i, LevelSector (chainPeriod θ) H θ r i,
      diam (levelLocus S n) ≤ B/(((θ 0).den:ℝ)*(chainPeriod θ (n+1):ℝ)^2)

def Start (n : ℕ) :=
  ∃ Q B : ℝ, 0 < B ∧ ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ},
    FromMain θ (H,r) → Signed θ n → High Q θ n →
    ∀ S : ∀ i, LevelSector (chainPeriod θ) H θ r i, ∀ j ≥ n,
      radius S n j < 8/((θ n).den:ℝ) ∧ ∀ c ∈ levelLocus S j,
      ‖log (levelMultiplier S n c)-turnLog (θ n)‖ ≤ B/((θ n).den:ℝ)^2

theorem signed_short (hs : α.num = 1 ∨ α.num = -1) (hq : 1 < α.den) :
    Short 1 α := by
  refine ⟨[(α.num,α.den)],by simp,?_,by simp,?_⟩
  · intro d hd
    rw [List.mem_singleton] at hd
    subst d; exact ⟨hs,hq⟩
  · simpa only [valueCF,add_zero] using Rat.num_div_den α

theorem signed_angle (hs : α.num = 1 ∨ α.num = -1) : |(α:ℝ)| = 1/(α.den:ℝ) := by
  rw [Rat.cast_def,abs_div,abs_of_nonneg (by positivity : 0 ≤ (α.den:ℝ))]
  rcases hs with he|he <;> simp [he]

theorem size_of_bound (hb : ParameterBound n 1) : Size n := by
  obtain ⟨ε,hε,B,hB,hb⟩ := hb
  refine ⟨max 2 (1/ε),B,hB,?_⟩
  intro θ H r h hs hq S
  have ha (i : ℕ) (hi : i ≤ n) : |(θ i:ℝ)| < ε := by
    rw [signed_angle (hs i hi)]
    have hp : (0:ℝ) < (θ i).den := by exact_mod_cast (θ i).den_pos
    rw [div_lt_iff₀ hp,mul_comm,← div_lt_iff₀ hε]
    exact (le_max_right _ _).trans_lt (hq i hi)
  have hw := signed_blocks (n := n+1) (K := (2:ℝ)) θ
    (fun i hi => hs i (by omega))
    (fun i hi => (le_max_left _ _).trans_lt (hq i (by omega)))
  have ht := hb h S (fun i hi => signed_short (hs i hi) (h.2.large i))
    (fun i hi _ => ha i hi)
    (show Valid [digitOf (θ 0)] from hw.valid le_rfl (Nat.succ_pos n))
    (hw _ (Nat.succ_pos n)).2.2 (levelLocus S n) (Or.inr ⟨n,le_rfl,Subset.rfl⟩)
  rw [den_product] at ht
  rcases hs 0 (Nat.zero_le n) with he|he <;> simpa [digitOf,he] using ht

end LeanLibrary.FixedCopyStart
