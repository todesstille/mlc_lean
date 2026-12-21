module

public import LeanLibrary.ComplexDynamics.BoundedDropAccuracy.Window

/-! BoundedDropAccuracy — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropAccuracy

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

/-- The uniform threshold is independent of D and of the length m+1.
Only the final m+1 entries need to exceed Z. The additive cost G can
depend on m. The coefficient of the word length cannot. -/
def WindowBounds (A : System) (d : ℕ) (Q D C : ℝ) :=
  ∀ m ≥ 2, Start m → ∃ Z G : ℝ, ∀ {P : Plane} {n b}, b+m = n → d < n →
    Signed P.angle n → High Q P.angle n → Drops P.q D (n+1) →
    High Z (P.drop b).angle m →
    ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
      |Real.log (diam (levelLocus P.sectors n) / s (n+1))| ≤
        C*((n:ℝ)+1) + G + (9/2)/((m:ℝ)+1) * mass P.q (n+1)

theorem uniform (g : Inputs A d B) (hd : 1 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < 1)
    (losses : LossBounds d Q T κ K C α) :
    ∃ H ≥ (4:ℝ), ∀ D ≥ (1:ℝ), ∃ c : ℝ, 0 < c ∧ WindowBounds A d H D c := by
  let ρ := (α+1)/2
  have hh : α < ρ := by unfold ρ; linarith
  have hr' : ρ < 1 := by unfold ρ; linarith
  obtain ⟨q,hq,hc⟩ := terminal g hd ht hp hl ha hh losses
  obtain ⟨Q₀,C₀,h₀,hw⟩ := jumps A
  refine ⟨max q Q₀,hq.trans (le_max_left ..),?_⟩
  intro D hD
  have h1 := slope_pos A hD losses.k hp ρ
  refine ⟨slope A D ρ K κ + 3,by positivity,?_⟩
  intro m hm hs
  obtain ⟨Z,M,hM,hj⟩ := hw m hm hs
  refine ⟨Z,fixedFee A D κ C₀ M,?_⟩
  intro P n b he hn hu h hdrop hz
  obtain ⟨hv,J,hJ⟩ := hc hu (fun i hi => (le_max_left ..).trans_lt (h i hi)) hn
  obtain ⟨s,e⟩ := A.estimates hv.1 hv.2
  exact ⟨s,e,window g hv e hJ hd hp losses.k (ha.trans hh.le) hr' hD hdrop hj he
    (fun i hi => (le_max_right ..).trans_lt (h i hi)) hz hM h₀⟩

end LeanLibrary.BoundedDropAccuracy
