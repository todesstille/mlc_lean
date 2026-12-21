module

public import LeanLibrary.ComplexDynamics.MultiplierScales.Step

/-! MultiplierScales — Logarithm. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MultiplierScales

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

theorem primary_mass (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K) (hn : 0 < n) :
    |Real.log (scale D 1*((θ 0).den:ℝ)^2/‖(θ 0:ℂ)‖)| ≤ Real.log 35 := by
  obtain ⟨hl,hu⟩ := first d hw e hn
  have hp : (0:ℝ) < (θ 0).den := by exact_mod_cast (θ 0).den_pos
  have hh := (one_div_pos.mpr hp).trans_le (rational_lower (h.2.large 0))
  have hs : 1 ≤ scale D 1*((θ 0).den:ℝ)^2/‖(θ 0:ℂ)‖ := (le_div_iff₀ hh).mpr (by linarith)
  rw [abs_of_nonneg (Real.log_nonneg hs)]
  exact Real.log_le_log (zero_lt_one.trans_le hs) ((div_le_iff₀ hh).mpr hu)

def mass (D : ℕ → ℂ → ℂ) (θ : ℕ → ℚ) (i : ℕ) :=
  scale D i * (chainPeriod θ i:ℝ)^2 / ‖(θ 0:ℂ)‖

theorem mass_pos (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i ≤ n) : 0 < mass D θ i := by
  have hp : (0:ℝ) < (θ 0).den := by exact_mod_cast (θ 0).den_pos
  have hh := (one_div_pos.mpr hp).trans_le (rational_lower (h.2.large 0))
  have hc : (0:ℝ) < chainPeriod θ i := by exact_mod_cast all_positive h.2 i
  have hs := scale_pos h d hw e hi hin
  unfold mass
  positivity

theorem mass_step (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i < n) :
    mass D θ (i+1) = mass D θ i * (scale D (i+1)*((θ i).den:ℝ)^2/scale D i) := by
  have hs := scale_pos h d hw e hi hin.le
  unfold mass
  rw [chainPeriod,Nat.cast_mul]
  field_simp

/-- All signed blocks, with no loss per digit inside a block. -/
theorem accumulated (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (ha : ∀ i < n, ‖(θ i:ℂ)‖ ≤ targetR δ / 2) (hi : 0 < i) (hin : i ≤ n) :
    |Real.log (mass D θ i)| ≤ Real.log 35 +
      32/targetR δ * ∑ k ∈ Finset.range i, ‖(θ k:ℂ)‖ := by
  have ht := target_pos e.regime.1.pos
  induction i, hi using Nat.le_induction with
  | base =>
    have hh := primary_mass h d hw e hin
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    simpa [mass,chainPeriod] using hh
  | succ i hi ih =>
    have hh := adjacent h d hw e hi hin (ha i hin)
    have hp := mass_pos h d hw e hi (by omega)
    rw [mass_step h d hw e hi hin,Real.log_mul hp.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/17)
      hh.1).ne',Finset.sum_range_succ]
    exact (abs_add_le ..).trans ((add_le_add (ih (by omega)) hh.2.2.2).trans_eq (by ring))

end LeanLibrary.MultiplierScales
