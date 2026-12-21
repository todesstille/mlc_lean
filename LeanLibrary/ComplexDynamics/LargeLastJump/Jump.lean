module

public import LeanLibrary.ComplexDynamics.LargeLastJump.Window

/-! LargeLastJump — Jump. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LargeLastJump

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

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

theorem jumps (A : System) :
    ∃ Q C : ℝ, 0 < C ∧ ∀ d ≥ 2, Start d →
      ∃ Qd M : ℝ, 0 < M ∧ Jump A Q C d Qd M := by
  obtain ⟨Q,δ,C,hd,hc,ht⟩ := transfers A
  refine ⟨Q,hurdle C δ,hurdle_pos hc δ,?_⟩
  intro d he h
  obtain ⟨Qd,B,hb,hs⟩ := tail_start h
  refine ⟨Qd,136*17*(128*C+B),by positivity,?_⟩
  intro P n b s hen hv hq hq' e g hg
  obtain ⟨hr,ha⟩ := hs hen hv.1 hq'
  exact (singles g (by omega : b+1 < n)).diameter hc hd ht hv hq e hg hr hb ha

/-- Part II, Proposition A.1. With k=d+1 the claim holds already for
k ≥ 3. There is no assumption on growth, (A), (B), or a preferred
marking of logarithms off the small disks. -/
theorem proposition (g : Across Q C) :
    ∃ (A : System) (Q₀ C₀ : ℝ), 0 < C₀ ∧
      ∀ d ≥ 2, Start d → ∃ Qd M : ℝ, 0 < M ∧
        ∀ {P : Plane} {n b}, b+d = n → Signed P.angle n →
          High Q₀ P.angle n → High Qd (P.drop b).angle d →
          ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
          (C₀*W P b ≤ P.q n → diam (levelLocus P.sectors n) ≤ M * W P b * s (n+1)) := by
  obtain ⟨A,_,_,s⟩ := g.system 0 0
  obtain ⟨Q₀,C₀,hc,hh⟩ := jumps A
  refine ⟨A,max Q₀ A.Q,C₀,hc,?_⟩
  intro d hd h
  obtain ⟨Qd,M,hm,hj⟩ := hh d hd h
  refine ⟨Qd,M,hm,?_⟩
  intro P n b hnb hu hq hd'
  have v : Valid A P n := ⟨hu,fun i hi => (le_max_right ..).trans_lt (hq i hi)⟩
  obtain ⟨s',e⟩ := A.estimates v.1 v.2
  exact ⟨s',e,hj hnb v (fun i hi => (le_max_left ..).trans_lt (hq i hi)) hd' e (s v)⟩

end LeanLibrary.LargeLastJump
