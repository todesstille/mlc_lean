module

public import LeanLibrary.ComplexDynamics.MultiplierScales.Logarithm

/-! MultiplierScales — Result. -/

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

theorem scale_estimate (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (ha : ∀ i < n, ‖(θ i:ℂ)‖ ≤ targetR δ / 2) (hi : 0 < i) (hin : i ≤ n) :
    |Real.log (scale D i) + 2*Real.log (chainPeriod θ i:ℝ) - Real.log ‖(θ 0:ℂ)‖| ≤
      Real.log 35 + 32/targetR δ * ∑ k ∈ Finset.range i, ‖(θ k:ℂ)‖ := by
  have hh := accumulated h d hw e ha hi hin
  have hp : (0:ℝ) < (θ 0).den := by exact_mod_cast (θ 0).den_pos
  have hu := (one_div_pos.mpr hp).trans_le (rational_lower (h.2.large 0))
  have hc : (0:ℝ) < chainPeriod θ i := by exact_mod_cast all_positive h.2 i
  have hs := scale_pos h d hw e hi hin
  rw [mass,Real.log_div (by positivity) hu.ne',Real.log_mul hs.ne' (by positivity),
    Real.log_pow,Nat.cast_ofNat] at hh
  exact hh

theorem unit_scale (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (ha : ∀ i < n, ‖(θ i:ℂ)‖ ≤ targetR δ / 2) (hs : ∀ i < n,
      (θ i).num = 1 ∨ (θ i).num = -1) (hi : 0 < i) (hin : i ≤ n) :
    |Real.log (scale D i) + 2*Real.log (chainPeriod θ i:ℝ) + Real.log ((θ 0).den:ℝ)| ≤
      Real.log 35 + 32/targetR δ * ∑ k ∈ Finset.range i, 1/((θ k).den:ℝ) := by
  have hh := scale_estimate h d hw e ha hi hin
  have he (k) (hk : k < n) : ‖(θ k:ℂ)‖ = 1/((θ k).den:ℝ) := by
    rw [Complex.norm_ratCast,signed_angle (hs k hk)]
  rw [he 0 (hi.trans_le hin),one_div,Real.log_inv,sub_neg_eq_add] at hh
  exact hh.trans_eq (by
    congr 2
    exact Finset.sum_congr rfl fun k hk => he k ((Finset.mem_range.mp hk).trans_le hin))

/-- Uniform two-point bounds on the reduced physical chart. -/
theorem two_points (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i ≤ n) (hx : ‖x‖ ≤ targetR δ/8) (hy : ‖y‖ ≤ targetR δ/8) :
    scale D i * ‖x-y‖/68 ≤ ‖chart D i x-chart D i y‖ ∧
    ‖chart D i x-chart D i y‖ ≤ 68*scale D i*‖x-y‖ :=
  (regular h d hw e hi hin).norm_chord hx hy

end LeanLibrary.MultiplierScales
