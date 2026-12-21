module

public import LeanLibrary.ComplexDynamics.FirstDiskChord.Factor

/-! FirstDiskChord — Result. -/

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

theorem primary_chord (d : Tower H θ w D δ n) (hw : Blocks K θ w n)
    (e : RotationTree.Setup C l μ δ K) (hi : 0 < i) (hin : i ≤ n)
    (hu : u ∈ ball 0 (targetR δ)) (hv : v ∈ ball 0 (targetR δ)) :
    ‖(θ 0:ℂ)‖*‖D i u-D i v‖/8 ≤ dist (param (D i u)) (param (D i v)) ∧
    dist (param (D i u)) (param (D i v)) ≤ 105*‖(θ 0:ℂ)‖*‖D i u-D i v‖ :=
  chord e.regime.1 (hw.short_angle e (by omega)) (tower_patch d hw e hi hin hu)
    (tower_patch d hw e hi hin hv)

/-- Univalence holds on the physical parameter disk. The period is arbitrary. -/
theorem parameter_injective (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i ≤ n) :
    InjOn (param ∘ D i) (ball 0 (targetR δ)) := by
  intro u hu v hv he
  have hh := (primary_chord d hw e hi hin hu hv).1
  change param (D i u) = param (D i v) at he
  rw [he,dist_self] at hh
  have hq : (0:ℝ) < ((θ 0).den:ℝ) := by exact_mod_cast (θ 0).den_pos
  have hp := (one_div_pos.mpr hq).trans_le (rational_lower (h.2.large 0))
  apply (d.charts i hin).node.injective hu hv
  by_contra hn
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact hh.not_gt (by positivity)

/-- The exponential dependence here is used for a fixed-height
threshold only. -/
theorem physical_bound (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i ≤ n)
    (hu : u ∈ ball 0 (targetR δ)) (hv : v ∈ ball 0 (targetR δ)) :
    let p := (chainPeriod θ i:ℝ)
    let q := ((θ 0).den:ℝ)
    (1/(56 * q * 2^i * p^2)) * ‖kappa*u-kappa*v‖ ≤
      dist (param (D i u)) (param (D i v)) := by
  intro p q
  have hb := ((d.charts _ hin).bounds _ hu _ hv).2
  have hs := (primary_chord d hw e hi hin hu hv).1
  have hh := rational_lower (h.2.large 0)
  have hq : 0 < q := by unfold q; exact_mod_cast (θ 0).den_pos
  have hp : 0 < p := by unfold p; exact_mod_cast all_positive h.2 i
  have hk : ‖kappa‖ ≤ 7 := by rw [kappa_length]; linarith [Real.pi_lt_d2]
  rw [← mul_sub,norm_mul]
  calc
    _ ≤ (1/(56*q*2^i*p^2))*(7*(2^i*(‖D i u-D i v‖*p^2))) := by gcongr
    _ = (1/q)*‖D i u-D i v‖/8 := by field_simp; ring
    _ ≤ ‖(θ 0:ℂ)‖*‖D i u-D i v‖/8 := by gcongr
    _ ≤ _ := hs

end LeanLibrary.FirstDiskChord
