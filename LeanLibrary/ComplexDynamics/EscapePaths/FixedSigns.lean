module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhysicalSide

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

def SameSigns (f : ℕ → Frame d R) : Prop :=
  ∀ n i, i ≤ d → ((f n).ang i).num = ((f 0).ang i).num

theorem fixed_signs (f : ℕ → Frame d R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SameSigns (fun n => f (φ n)) := by
  let code := fun n (i : Fin (d+1)) => decide (((f n).ang i.val).num = 1)
  obtain ⟨s,h⟩ := Finite.exists_infinite_fiber code
  let g := Nat.Subtype.orderIsoOfNat (code ⁻¹' {s})
  refine ⟨fun n => (g n).val,fun _ _ h => g.strictMono h,?_⟩
  intro n i hi
  have he (m : ℕ) : code (g m).val = s := (g m).property
  have hb := congrFun ((he n).trans (he 0).symm) (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (d+1))
  simp only [code,decide_eq_decide] at hb
  rcases (f (g 0).val).signed i hi with hp|hm
  · exact (hb.mpr hp).trans hp.symm
  rcases (f (g n).val).signed i hi with hp|hn
  · exact False.elim (by have := hb.mp hp; omega)
  exact hn.trans hm.symm

theorem of_fixed_signs
    (h : ∀ {R : ℝ}, 0 < R → ∀ f : ℕ → Frame d R, Divergent f → SameSigns f →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Model (fun n => (f (φ n)).phase)) : TowerInput d := by
  intro R hR f hf
  obtain ⟨φ,hφ,hs⟩ := fixed_signs f
  obtain ⟨ψ,hψ,hm⟩ := h hR _ (hf.along hφ.tendsto_atTop) hs
  exact ⟨φ ∘ ψ,hφ.comp hψ,hm⟩

open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks LeanLibrary.UniformCopyRate

theorem paper_of_models (hs : TowerInput 1) (hh : ∀ d ≥ 3, TowerInput d) :
    ∃ δ > (0:ℝ), ∀ (P : Plane) (b : ℕ), UnitTail (P.drop b) →
      (Envelope (P.drop b) → Conclusion P) ∧
      (Grows (P.drop b) → Monotone (P.drop b).q → Conclusion P) ∧
      (Grows (P.drop b) →
        (∀ m : ℕ, ∃ d ≥ m, Tests (P.drop b) δ d) → Conclusion P) :=
  first_paper hs.supply fun d hd => TowerInput.supply (hh d hd)

end LeanLibrary.EscapePaths
