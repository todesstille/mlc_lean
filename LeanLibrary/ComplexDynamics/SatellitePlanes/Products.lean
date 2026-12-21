module

public import LeanLibrary.ComplexDynamics.SatellitePlanes.Address

/-! SatellitePlanes — Products. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatellitePlanes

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
variable {n k b d : ℕ}

/-- Identification by the exact rational address, including the roots. -/
theorem match_shift (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) {P : Plane} (ha : ∀ k, P.angle k = θ (i+k+1)) :
    P.comp = (fun j => levelMap S i '' H (i+j+1)) ∧
    P.root = (fun j => levelMap S i (r (i+j+1))) := by
  have g := shifted_main h S i
  rw [← funext ha] at g
  exact chains_agree P.main.2 g.2 (P.main.1.trans g.1.symm)

theorem shift_root (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) {P : Plane} (ha : ∀ k, P.angle k = θ (i+k+1)) (k : ℕ) :
    (towerRoot S i).tune (towerRoot P.sectors k) = towerRoot S (i+k+1) := by
  let T : ShiftSectors S i := (tower_exists (shifted_chain h S i)).some
  have hr : towerRoot P.sectors k = towerRoot T k :=
    Root.point_injective (congrFun (match_shift h S i ha).2 k)
  rw [hr,tower_product h S i T k]

theorem copy_image (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) {P : Plane} (ha : ∀ k, P.angle k = θ (i+k+1)) (k : ℕ) :
    levelMap S i '' levelLocus S (i+k+1) = levelLocus P.sectors k := by
  rw [← tower_locus,← shift_root h S i ha k,← tower_locus P.sectors]
  apply Root.product_image
  · rw [tower_locus]
    exact continuous_level S i
  · rw [tower_locus]
    intro x hx
    exact ((towerRoot S i).wake_action (S i).data.wake).mpr (levelMap_spec hx)

def Shrinks (S : ∀ i, LevelSector p H θ r i) : Prop :=
  Tendsto (fun j => diam (levelLocus S j)) atTop (𝓝 0)

/-- The prefix incurs no regularity or quantitative hypothesis. -/
theorem shrink_shift (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) {P : Plane} (ha : ∀ k, P.angle k = θ (i+k+1)) :
    Shrinks S ↔ Shrinks P.sectors := by
  unfold Shrinks
  rw [← tendsto_add_atTop_iff_nat (i+1)]
  simpa only [shift_root h S i ha,tower_locus,show ∀ k : ℕ, k+(i+1) = i+k+1 by intros; omega]
    using Root.product_shrinking (l:=atTop) (towerRoot S i) (towerRoot P.sectors)

theorem local_conclusion (h : SatelliteChain p H θ r) (s : Shrinks S) :
    ∃ c, (⋂ i, levelLocus S i) = {c} ∧ LeanLibrary.CompactSides.ConnectedAtPoint mandelbrotSet c := by
  simp only [← central_eq_level]
  apply local_of_small_central h S
  intro ε hε
  obtain ⟨i,hi⟩ := (s.eventually (gt_mem_nhds hε)).exists
  exact ⟨i,by rw [central_eq_level]; exact hi⟩

end LeanLibrary.SatellitePlanes
