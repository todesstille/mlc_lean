module

public import LeanLibrary.ComplexDynamics.BoundedDropLimit.Growth

/-! BoundedDropLimit — Limit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropLimit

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
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

open LeanLibrary.BoundedDropMass

open LeanLibrary.BoundedDropAccuracy

open LeanLibrary.SatelliteShrinking

theorem normalized (h : WindowBounds A d Q D C) (hq : 4 ≤ Q)
    (u : UnitTail P) (hh : ∀ i, Q < P.q i)
    (hd : ∀ n, Drops P.q D n) (hg : Grows P)
    (hm : 2 ≤ m) (hs : Start m) :
    ∃ G : ℝ, ∀ᶠ n in atTop,
      dist (Real.log (diam (levelLocus P.sectors n)) / Real.log (chainPeriod P.angle (n+1):ℝ))
        (-2) ≤ ((C+32/A.R)*((n:ℝ)+1)+G)/mass P.q (n+1) + (9/2)/((m:ℝ)+1) := by
  obtain ⟨Z,G,hz⟩ := h m hm hs
  refine ⟨G+Real.log 35+Real.log (P.q 0),?_⟩
  filter_upwards [final_window hg m Z,eventually_gt_atTop d] with n hn hdn
  obtain ⟨s,e,he⟩ := hz (Nat.sub_add_cancel hn.1) hdn (u n) (fun i _ => hh i) (hd (n+1)) hn.2
  have hp := mass_pos (fun i => hq.trans (hh i).le) n
  have ht := error_from_ratio e he
  rw [Real.dist_eq,period_log,sub_neg_eq_add,
    show Real.log (diam (levelLocus P.sectors n)) / mass P.q (n+1) + 2 =
      (Real.log (diam (levelLocus P.sectors n)) + 2*mass P.q (n+1))/mass P.q (n+1) by
        field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem bounded_limit (h : WindowBounds A d Q D C) (hq : 4 ≤ Q)
    (u : UnitTail P) (hh : ∀ i, Q < P.q i)
    (hd : ∀ n, Drops P.q D n) (hg : Grows P)
    (hs : ∀ l : ℕ, ∃ m ≥ l, Start m) : Asymptotic P := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l,hl⟩ := exists_nat_gt ((9:ℝ)/ε)
  obtain ⟨m,hm,hm'⟩ := hs (l+2)
  have he : (9/2)/((m:ℝ)+1) < ε/2 := by
    have hh : (l:ℝ) ≤ m := by exact_mod_cast (show l ≤ m by omega)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hε).mp hl]
  obtain ⟨G,hG⟩ := normalized h hq u hh hd hg (show 2 ≤ m by omega) hm'
  have ht := fixed_cost_small (fun i => hq.trans (hh i).le) hg (C+32/A.R) G
  filter_upwards [hG,ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  exact hn.trans_lt ((add_lt_add hn' he).trans_eq (add_halves ε))

end LeanLibrary.BoundedDropLimit
