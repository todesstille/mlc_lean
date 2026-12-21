module

public import LeanLibrary.ComplexDynamics.ParentLogExpansion.Expansion

/-! ParentLogExpansion — Reading. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentLogExpansion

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

theorem real_nonnegative (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) : 0 ≤ (log (levelMultiplier S i z)).re := by
  rw [log_re]
  exact Real.log_nonneg (multiplier_range h hij hz).2

theorem kappa_coord (S : ∀ i, LevelSector p H θ r i) (i : ℕ) (c : ℂ) :
    kappa * coordinate S i c = log (levelMultiplier S i c) :=
  mul_div_cancel₀ _ (norm_pos_iff.mp kappa_pos)

/-- Exact principal lifts on adjacent levels, at a common physical parameter. -/
theorem lifts (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) (d : Tower H θ w D δ n)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hij : i+1 ≤ j) (hj : j < n) (hs : radius S (i+1) j < ‖kappa‖*targetR δ)
    (hz : z ∈ levelLocus S j) :
    let a := turnLog (θ i)
    let M := log (levelMultiplier S i z)
    let L := log (levelMultiplier S (i+1) z)
    let q := ((θ i).den:ℝ)
    ‖M‖ ≤ 1 ∧ ‖scaled a M q‖ ≤ 4*‖L‖ ∧ ‖scaled a M q-L‖ ≤ error δ*‖L‖^2 := by
  have hi : i < n := by omega
  obtain ⟨b,g,hg,ht,_⟩ := (d.next _ hi).inverse
  have ha := (hw i hi).2.2
  rw [ha] at ht
  have h₀ := d.nested (i := i+1) e hw hj
  have he := parent h.2 S h₀ hij (d.charts _ hi.le).node ht hs hz
  let u := coordinate S (i+1) z
  have hu : u ∈ ball 0 (targetR δ) := by
    unfold u
    rw [mem_ball_zero_iff,coordinate,norm_div,div_lt_iff₀ kappa_pos,mul_comm]
    exact (point_le h.2 hij hz).trans_lt hs
  have hM : ‖kappa * fractions (w i) (g u)‖ ≤ 1 := short h₀.small (ht.inside hu)
  have heq : log (levelMultiplier S i z) = kappa * fractions (w i) (g u) := by
    rw [he];exact small_log hM
  have hx := expand hg e.regime.1.small hu (hw.valid e.large hi)
  dsimp only [size] at hx
  rw [ha,show kappa*u = _ from kappa_coord S (i+1) z,← heq] at hx
  exact ⟨by rw [heq]; exact hM,hx⟩

theorem read (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) (d : Tower H θ w D δ n)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hij : i+1 ≤ j) (hj : j < n) (hs : radius S (i+1) j < ‖kappa‖*targetR δ)
    (hz : z ∈ levelLocus S j) :
    let a := turnLog (θ i)
    let M := log (levelMultiplier S i z)
    let L := log (levelMultiplier S (i+1) z)
    let q := ((θ i).den:ℝ)
    L.re + q^2*M.re ≤ error δ*‖L‖^2 ∧ L.re ≤ error δ*‖L‖^2 ∧
    M.re ≤ error δ*(‖L‖/q)^2 ∧ ‖M-a‖ ≤ 4*‖L‖/q^2 := by
  obtain ⟨_,h₁,h₂⟩ := lifts h e hw d S hij hj hs hz
  have hp : (0:ℝ) < (θ i).den := by exact_mod_cast (θ i).den_pos
  exact bending hp (by simp [turnLog]) (real_nonnegative h.2 hij hz)
    (real_nonnegative h.2 (by omega : i ≤ j) hz) h₁ h₂

end LeanLibrary.ParentLogExpansion
