module

public import LeanLibrary.ComplexDynamics.EscapePaths.BoundaryModel

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

/-- The height-by-height criterion allows different end geometry at
different heights, and a bound depending on the chosen subsequence. -/
def LimitCrossings (d : ℕ) : Prop :=
  ∀ {R : ℝ}, 0 < R → ∀ f : ℕ → Frame d R, Divergent f → SameSigns f →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f (φ n)).phase B

theorem TowerInput.limits (h : TowerInput d) : LimitCrossings d := by
  intro R hR f hf _
  obtain ⟨φ,hφ,hm⟩ := h hR f hf
  exact ⟨φ,hφ,hm.crossing⟩

theorem LimitCrossings.supply (h : LimitCrossings d) : Supply d := by
  by_contra hn
  obtain ⟨R,hR,f,hf,hb⟩ := bad_charts hn
  obtain ⟨φ,hφ,hs⟩ := fixed_signs f
  obtain ⟨ψ,hψ,B,_,hc⟩ := h hR _ (hf.along hφ.tendsto_atTop) hs
  obtain ⟨n,hc',hle⟩ := (hc.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (hφ.comp hψ).tendsto_atTop).eventually (eventually_ge_atTop B))).exists
  exact hb _ (crossing_mono hc' (by change B ≤ (φ (ψ n):ℝ) at hle; linarith))

open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks LeanLibrary.UniformCopyRate

theorem paper_of_limits (hs : LimitCrossings 1) (hh : ∀ d ≥ 3, LimitCrossings d) :
    ∃ δ > (0:ℝ), ∀ (P : Plane) (b : ℕ), UnitTail (P.drop b) →
      (Envelope (P.drop b) → Conclusion P) ∧
      (Grows (P.drop b) → Monotone (P.drop b).q → Conclusion P) ∧
      (Grows (P.drop b) →
        (∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) δ d) → Conclusion P) :=
  first_paper hs.supply fun d hd => LimitCrossings.supply (hh d hd)

end LeanLibrary.EscapePaths
