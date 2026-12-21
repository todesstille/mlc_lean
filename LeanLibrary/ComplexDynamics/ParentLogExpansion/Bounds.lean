module

public import LeanLibrary.ComplexDynamics.ParentLogExpansion.Reading

/-! ParentLogExpansion — Bounds. -/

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

/-- The threshold and the coefficient depend only on the common disk. -/
def cutoff (δ : ℝ) := ‖kappa‖*targetR δ / 2

theorem limits (e : RotationTree.Setup C l μ δ K) :
    0 < cutoff δ ∧ cutoff δ ≤ 1 ∧ 8 ≤ error δ := by
  have hp := e.regime.1.pos
  have ht := target_pos hp
  have hk := kappa_pos
  refine ⟨by unfold cutoff; positivity,?_,error_ge hp⟩
  rw [cutoff,kappa_length]
  unfold targetR scaleR
  nlinarith [e.regime.1.small,Real.pi_lt_d2,Real.pi_pos]

theorem below {x : ℝ} (hd : 0 < δ) (hx : x ≤ cutoff δ) : x < ‖kappa‖*targetR δ := by
  have hh := mul_pos kappa_pos (target_pos hd)
  unfold cutoff at hx
  linarith

/-- Part I, (2.2), real-part estimate on actual copies. The geometric
constant is freely enlargable for use with comparisons. -/
theorem whole {B : ℝ} (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hi : 0 < i) (hij : i ≤ j) (hj : j < n) (hB : error δ ≤ B) :
    Reading (levelLocus S j) (levelMultiplier S i) B (cutoff δ) (radius S i j) := by
  obtain ⟨d,hd⟩ := coherent h e hw
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  apply reading h.2 hij
  intro hs z hz
  have he := read h e hw hd S hij hj (below e.regime.1.pos hs) hz
  exact he.2.1.trans (by gcongr)

/-- Part I, (2.3), for the nearest parent log, with R the actual
maximum for the child over the entire copy. -/
theorem previous {B : ℝ} (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hij : i+1 ≤ j) (hj : j < n) (hB : error δ ≤ B)
    (hs : radius S (i+1) j ≤ cutoff δ) (hz : z ∈ levelLocus S j) :
    let M := log (levelMultiplier S i z)
    let q := ((θ i).den:ℝ)
    let R := radius S (i+1) j
    M.re ≤ B*(R/q)^2 ∧ ‖M-turnLog (θ i)‖ ≤ B*R/q^2 := by
  obtain ⟨d,hd⟩ := coherent h e hw
  have hh := point_le h.2 hij hz
  have he := read h e hw hd S hij hj (below e.regime.1.pos hs) hz
  have hb : 4 ≤ B := by linarith [(limits e).2.2]
  exact ⟨he.2.2.1.trans (by gcongr),he.2.2.2.trans (by gcongr)⟩

end LeanLibrary.ParentLogExpansion
