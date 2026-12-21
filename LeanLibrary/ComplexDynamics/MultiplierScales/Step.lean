module

public import LeanLibrary.ComplexDynamics.MultiplierScales.Scale

/-! MultiplierScales — Step. -/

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

theorem adjacent (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i < n) (ha : ‖(θ i:ℂ)‖ ≤ targetR δ / 2) :
    let a := scale D (i+1) * ((θ i).den:ℝ)^2 / scale D i
    1/17 ≤ a ∧ a ≤ 17 ∧ |a-1| ≤ 32*(‖(θ i:ℂ)‖/targetR δ) ∧
      |Real.log a| ≤ 32*(‖(θ i:ℂ)‖/targetR δ) := by
  have hh := (regular h d hw e hi hin.le).ratio
    (show dist (θ i:ℂ) 0 ≤ targetR δ/2 by rwa [dist_zero_right])
  rw [dist_zero_right,← scale_formula d hw e hin] at hh
  exact hh

theorem first (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K) (hn : 0 < n) :
    let s := scale D 1 * ((θ 0).den:ℝ)^2
    3*‖(θ 0:ℂ)‖ ≤ s ∧ s ≤ 35*‖(θ 0:ℂ)‖ := by
  have he : chart D 0 = param := by rw [chart,d.first,comp_id]
  have hx : (θ 0:ℂ) ∈ ball 0 δ := by
    refine ball_subset_ball ?_ (hw.short_angle e hn)
    unfold targetR scaleR; linarith [e.regime.1.pos]
  have hu : ‖turn (θ 0:ℂ)‖ = 1 := by rw [turn,kappa,norm_exp];simp
  dsimp only
  rw [scale_formula d hw e hn,he,(param_deriv _).deriv,norm_div,norm_mul,norm_mul,
    Complex.norm_two,kappa_length,hu,one_mul,norm_sub_rev (1:ℂ)]
  have hl := e.regime.1.lower _ hx
  have hb := e.regime.1.upper _ hx
  have hp := Real.pi_gt_three
  have hq := Real.pi_lt_d2
  constructor <;> nlinarith [norm_nonneg (turn (θ 0:ℂ)-1),norm_nonneg (θ 0:ℂ)]

end LeanLibrary.MultiplierScales
