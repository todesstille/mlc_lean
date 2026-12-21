module

public import LeanLibrary.ComplexDynamics.ParentLogExpansion.Bounds

/-! ParentLogExpansion — Result. -/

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

theorem radius_previous {B : ℝ} (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hij : i+1 ≤ j) (hj : j < n) (hB : error δ ≤ B)
    (hs : radius S (i+1) j ≤ cutoff δ) (ha : (θ i).num = 1 ∨ (θ i).num = -1) :
    radius S i j ≤ (7+B)/((θ i).den:ℝ) := by
  obtain ⟨x,hx,he⟩ := (greatest h.2 S (show i ≤ j by omega)).1
  have hh := previous h e hw S hij hj hB hs hx
  have hp : (1:ℝ) ≤ ((θ i).den:ℝ) := by exact_mod_cast (θ i).den_pos
  have h₁ := parent_size (by linarith [(limits e).2.2] : 1 ≤ B) hp
    (hs.trans (limits e).2.1) (unit_turn ha).2 hh.2
  dsimp only at he
  rw [amplitude,mul_div_assoc,he] at h₁
  linarith

/-- Uniform in the height, the block lengths, the signs, and the final
level. In this theorem no assumption on diameters or straightening is used. -/
theorem uniform :
    ∃ B r₀ K : ℝ, 8 ≤ B ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 2 ≤ K ∧
    ∀ {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ} {n : ℕ} {w : ℕ → List ℤ},
    FromMain θ (H,r) → Blocks K θ w n →
    ∀ S : ∀ i, LevelSector (chainPeriod θ) H θ r i, ∀ i j, i+1 ≤ j → j < n →
    Reading (levelLocus S j) (levelMultiplier S (i+1)) B r₀ (radius S (i+1) j) ∧
    (radius S (i+1) j ≤ r₀ → ∀ c ∈ levelLocus S j,
      let a := turnLog (θ i)
      let M := log (levelMultiplier S i c)
      let L := log (levelMultiplier S (i+1) c)
      let q := ((θ i).den:ℝ)
      ‖scaled a M q - L‖ ≤ B*‖L‖^2 ∧
      L.re + q^2*M.re ≤ B*‖L‖^2 ∧
      ‖M-a‖ ≤ 4*‖L‖/q^2) := by
  obtain ⟨C,_,hb⟩ := RotationTree.setup
  obtain ⟨l,hl⟩ := hb.exists
  obtain ⟨δ,K,e⟩ := hl 0
  obtain ⟨hp,hu,he⟩ := limits e
  refine ⟨error δ,cutoff δ,K,he,hp,hu,e.large,?_⟩
  intro θ H r n w h hw S i j hij hj
  refine ⟨whole h e hw S (Nat.succ_pos _) hij hj le_rfl,?_⟩
  intro hs c hc
  obtain ⟨D,d⟩ := coherent h e hw
  have ha := below e.regime.1.pos hs
  have h₁ := lifts h e hw d S hij hj ha hc
  have h₂ := read h e hw d S hij hj ha hc
  exact ⟨h₁.2.2,h₂.1,h₂.2.2.2⟩

end LeanLibrary.ParentLogExpansion
