module

public import LeanLibrary.ComplexDynamics.MultiplierScales.Result

/-! Part I. Root positions, physical reading and lower bounds on full copy diameters. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReadingPhysicalMarks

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

open LeanLibrary.MultiplierScales

theorem at_next_root (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hi : i < n) :
    chart D i (θ i) = r i := by
  have ha := hw.short_angle e hi
  exact (anchor h.2 S (d.charts _ hi.le).node ha
    (short (d.nested (i := i) e hw hi).small ha)).1

theorem at_root (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hi : i < n) :
    chart D (i+1) 0 = r i := by
  obtain ⟨_,_,_,ht,_⟩ := (d.next _ hi).inverse
  have ha := ht.base.trans (congrArg (fun q : ℚ => (q:ℂ)) (hw i hi).2.2)
  exact ht.comp.eq_of_nhds.trans
    ((congrArg (chart D i) ha).trans (at_next_root h d hw e S hi))

theorem lower_diameter (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i)
    (hi : i < n) :
    scale D (i+1) * targetR δ / 544 ≤ diam (levelLocus S i) := by
  let z := ((targetR δ / 8 : ℝ):ℂ)
  have hp := target_pos e.regime.1.pos
  have hz : ‖z‖ = targetR δ/8 := by simp [z,abs_of_pos hp]
  have hu : z ∈ upper (targetR δ) :=
    ⟨mem_ball_zero_iff.mpr (by rw [hz];linarith),by simp [z]⟩
  have ht := (two_points h d hw e (Nat.succ_pos i) hi hz.le
    (show ‖(0:ℂ)‖ ≤ targetR δ/8 by rw [norm_zero]; positivity)).1
  rw [sub_zero,hz,at_root h d hw e S hi,← dist_eq_norm] at ht
  exact (show scale D (i+1) * targetR δ / 544 = scale D (i+1) * (targetR δ/8) / 68
    by ring).trans_le (ht.trans (dist_le_diam_of_mem (copy_compact S i).isBounded
      (in_child S (d.charts _ hi).node hu) (copy_mem S i)))

end LeanLibrary.ReadingPhysicalMarks
