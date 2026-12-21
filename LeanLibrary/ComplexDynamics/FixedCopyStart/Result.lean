module

public import LeanLibrary.ComplexDynamics.FixedCopyStart.Height
public import LeanLibrary.ComplexDynamics.PrimaryCascade.Result

/-! FixedCopyStart — Result. -/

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

/-- The factor 2ⁿ occurs in the centered error, not in the numerator
of the starting bound. -/
theorem of_size (hn : 0 < n) (hb : Size n) : Start n := by
  obtain ⟨Q,B,hB,hb⟩ := hb
  obtain ⟨C,_,hh⟩ := RotationTree.setup
  obtain ⟨l,h₀⟩ := hh.exists
  obtain ⟨δ,K,e⟩ := h₀ 0
  let R := ‖kappa‖*targetR δ
  have hp : 0 < R := mul_pos kappa_pos (target_pos e.regime.1.pos)
  let A := 56*2^n*B
  have hA : 0 < A := by unfold A; positivity
  let Q₀ := max (max K Q) (max A (8/R))
  refine ⟨Q₀,A,hA,?_⟩
  intro θ H r h hs hq S
  have he (i : ℕ) (hi : i ≤ n) := max_lt_iff.mp
    (show max (max K Q) (max A (8/R)) < ((θ i).den:ℝ) from hq i hi)
  have hw := signed_blocks (n := n+1) (K := K) θ
    (fun i hi => hs i (by omega)) (fun i hi => (max_lt_iff.mp (he i (by omega)).1).1)
  obtain ⟨D,d⟩ := coherent h e hw
  have ha := hw.short_angle e (Nat.lt_succ_self n)
  have hm := d.nested (i := n) e hw (Nat.lt_succ_self n)
  have hN := (d.charts n (Nat.le_succ n)).node
  have hq₀ : (0:ℝ) < (θ 0).den := by exact_mod_cast (θ 0).den_pos
  have hq₁ : (0:ℝ) < (θ n).den := by exact_mod_cast (θ n).den_pos
  have hp' : (0:ℝ) < chainPeriod θ n := by exact_mod_cast all_positive h.2 n
  obtain ⟨hl,hu⟩ := max_lt_iff.mp (he n le_rfl).2
  have hd : 8/((θ n).den:ℝ) < R := by
    rw [div_lt_iff₀ hq₁,mul_comm]
    exact (div_lt_iff₀ hp).mp hu
  let s := 1/(56*((θ 0).den:ℝ)*2^n*(chainPeriod θ n:ℝ)^2)
  have h₁ : 0 < s := by unfold s;positivity
  have h₂ : diam (levelLocus S n) ≤ s*(A/((θ n).den:ℝ)^2) := by
    have hh' := hb h hs (fun i hi => (max_lt_iff.mp (he i hi).1).2) S
    refine hh'.trans_eq ?_
    unfold s A
    rw [chainPeriod,Nat.cast_mul]
    field_simp
  exact MarkContinuation.finite_start h.2 S hN ha h₁ hl (unit_turn (hs n le_rfl)).2
    (hd.le.trans hm.small) hd
    (fun u hu => physical_bound h d hw e hn (Nat.le_succ n) hu ha) h₂

/-- Only the upper rotation-limb bound at height n+1 is used. -/
theorem of_rotation (hn : 0 < n) (hb : RotationUpper n 1) : Start n :=
  of_size hn (size_of_bound (single_input hb))

theorem of_kapiamba (hn : 0 < n) (hb : Estimate (n+1) 1) : Start n :=
  of_rotation hn (FiniteLimbScale.upper hb)

end LeanLibrary.FixedCopyStart
