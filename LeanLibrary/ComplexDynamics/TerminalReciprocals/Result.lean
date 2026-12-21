module

public import LeanLibrary.ComplexDynamics.TerminalReciprocals.Entry

/-! TerminalReciprocals — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalReciprocals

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
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {x y a L M X Y : ℂ} {Z D μ : ℝ} {l : ℕ}

/-- Smallness at the penultimate parent forces entry at the last
child. The test only asks about one parent lift at each point. -/
def Entry (Q t : ℝ) :=
  ∀ {P : Plane} {j}, Signed P.angle (j+1) → High Q P.angle (j+1) →
    (∀ x ∈ levelLocus P.sectors (j+1), ∃ M, exp M = levelMultiplier P.sectors j x ∧
      ‖M‖ ≤ 1 ∧ ‖scaled (turnLog (P.angle j)) M (P.q j)‖ < t/2) →
    radius P.sectors (j+1) (j+1) < t

structure Control (A : System) (Q t : ℝ) : Prop where
  high : 8 ≤ Q
  pos : 0 < t
  read : t ≤ A.t
  small : A.C*t ≤ 1/2
  entry : Entry Q t

theorem control (A : System) : ∃ Q t : ℝ, Control A Q t := by
  obtain ⟨C,_,hb⟩ := LeanLibrary.RotationTree.setup
  obtain ⟨l,hl⟩ := hb.exists
  obtain ⟨δ,K,e⟩ := hl 0
  obtain ⟨hc,_,he⟩ := limits e
  have hp := A.one
  have hr := A.small
  let t := min A.t (min (cutoff δ) ((1/2)/(A.C+error δ)))
  have ht : 0 < t := by unfold t; positivity
  have h1 : t ≤ cutoff δ := (min_le_right ..).trans (min_le_left ..)
  have h2 : t ≤ (1/2)/(A.C+error δ) := (min_le_right ..).trans (min_le_right ..)
  have h3 := (le_div_iff₀ (by linarith : 0 < A.C+error δ)).mp h2
  have h4 : 0 < error δ := by linarith
  refine ⟨max 8 (max K (7/t)),t,le_max_left ..,ht,min_le_left ..,
    by linarith [mul_pos h4 ht],?_⟩
  intro P j hs hq h
  have hw := LeanLibrary.PhysicalDiskTower.signed_blocks (n := j+1+1) (K := K) P.angle
    (fun i hi => hs i (by omega))
    (fun i hi => ((le_max_left ..).trans (le_max_right ..)).trans_lt (hq i (by omega)))
  obtain ⟨D,d⟩ := LeanLibrary.PhysicalDiskTower.coherent P.main e hw
  have hl' : 7/t < P.q (j+1) :=
    ((le_max_right ..).trans (le_max_right ..)).trans_lt (hq _ le_rfl)
  have hg : ‖turnLog (P.angle (j+1))‖ < t := by
    apply (unit_turn (hs _ le_rfl)).2.trans_lt
    change 7/P.q (j+1) < t
    rw [div_lt_iff₀ (P.q_pos _)]
    linarith [(div_lt_iff₀ ht).mp hl']
  exact LeanLibrary.MarkContinuation.parent_test P.main e hw d P.sectors (by omega)
    hg (below e.regime.1.pos h1) (by nlinarith) h

theorem Control.at_plane (g : Control A Q t) (hs : Signed P.angle (j+1))
    (hq : High Q P.angle (j+1)) (hi : i ≤ j)
    (h : ∀ x ∈ P.X i (j+1), ∃ M, exp M = P.mark i j x ∧
      ‖M‖ ≤ 1 ∧ ‖scaled (turnLog (P.angle j)) M (P.q j)‖ < t/2) :
    P.rad i (j+1) (j+1) < t := by
  obtain ⟨h1,h2⟩ := P.word hs hq (show i ≤ j+1 by omega)
  unfold Plane.rad
  rw [Nat.sub_add_comm hi] at h1 h2 ⊢
  apply g.entry h1 h2
  rw [P.q_drop,P.angle_drop,Nat.add_sub_of_le hi]
  unfold Plane.X Plane.mark at h
  rw [Nat.sub_add_comm hi] at h
  exact h

end LeanLibrary.TerminalReciprocals
