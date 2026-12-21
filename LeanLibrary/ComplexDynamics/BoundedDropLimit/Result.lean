module

public import LeanLibrary.ComplexDynamics.BoundedDropLimit.Limit

/-! BoundedDropLimit — Result. -/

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

/-- Part II, Corollary A.2, second statement. The lower threshold is
fixed before the bound on drops and the word. Start depths only have
to be cofinal. -/
theorem corollary (g : Inputs A d B) (hd : 1 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < 1)
    (losses : LossBounds d Q T κ K C α) (hs : ∀ l : ℕ, ∃ m ≥ l, Start m) :
    ∃ H ≥ (4:ℝ), ∀ D ≥ (1:ℝ), ∀ P : Plane, UnitTail P → (∀ i, H < P.q i) →
      (∀ n, Drops P.q D n) → Grows P → Asymptotic P := by
  obtain ⟨H,hH,hw⟩ := BoundedDropAccuracy.uniform g hd ht hp hl ha hr losses
  refine ⟨H,hH,?_⟩
  intro D hD P hu hh h hg
  obtain ⟨c,_,hc⟩ := hw D hD
  exact bounded_limit hc hH hu hh h hg hs

/-- Part II, §4.1, the denominator loss estimate at the
actual last half-full mark. The extra threshold is only local. -/
theorem sum_bound (h : Terminal A P n d i T κ K α ρ C)
    (hr : ρ < 1) (hl : 0 ≤ ρ) (hd : 1 ≤ D) (hg : Drops P.q D n)
    (hh : ∀ j ∈ Finset.Ico (i+1) n, cap D ρ < P.q j ∧
      4*(8*K/κ)*Real.log (P.q j) ≤ P.q j) :
    ∑ j ∈ Finset.Ico (i+1) n, P.q j ≤ 4*(8*K/κ)*mass P.q (i+1) :=
  qloss hg hd P.q_one hl hr h.pred h.cut.upper h.budget.total hh

end LeanLibrary.BoundedDropLimit
