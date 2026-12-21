module

public import LeanLibrary.ComplexDynamics.EscapePaths.FreeLimit

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Result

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

/-- Only the implication from escape to the physical exterior is
needed. The tested compact phase disk may be prescribed arbitrarily. -/
def Physical (E : ℕ → ℂ → Set ℂ) (P : ℕ → ℂ → ℂ) :=
  ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ escaping E n, ‖z‖ ≤ R →
    z.im < 0 ∧ P n z ∉ baseSet

theorem arm_cross (hf : FreeEnd G E W (-1) i K n u)
    (hg : FreeEnd G E W 1 j M n w)
    (hh : JoinedIn (S ∩ escaping E n) u w)
    (hs : ∀ z ∈ S, ‖z‖ ≤ R) (hr : 2 ≤ R)
    (hp : ∀ z ∈ escaping E n, ‖z‖ ≤ R → z.im < 0 ∧ F z ∉ baseSet) :
    Crossing F R := by
  obtain ⟨A,hA,ha⟩ := hf.arm
  obtain ⟨B,hB,hb⟩ := hg.arm
  obtain ⟨p,hp'⟩ := hh
  have hc : IsPreconnected (A ∪ range p ∪ B) :=
    (ha.conn.union u ha.endpt (show u ∈ range p from ⟨0,p.source⟩) (isPreconnected_range p.continuous)).union w
      (Or.inr ⟨1,p.target⟩) hb.endpt hb.conn
  have hu : ∀ z ∈ A ∪ range p ∪ B, z ∈ escaping E n ∧ ‖z‖ ≤ R := by
    rintro z ((h|⟨t,rfl⟩)|h)
    · exact ⟨hA h,(ha.bd _ h).trans (by norm_num; exact hr)⟩
    · exact ⟨(hp' t).2,hs _ (hp' t).1⟩
    · exact ⟨hB h,(hb.bd _ h).trans (by norm_num; exact hr)⟩
  apply crossing_of_trace hc (closure_mono (fun _ hz => Or.inl (Or.inl hz)) ha.root)
    (closure_mono subset_union_right hb.root) (fun _ hz => (hu _ hz).2)
    (fun z hz => hp z (hu _ hz).1 (hu _ hz).2)
  rw [closure_union,closure_union,(isCompact_range p.continuous).isClosed.closure_eq]
  rintro z ((h|h)|h)
  · rcases ha.ends z h with hz|hz
    · exact Or.inl (Or.inl (Or.inl hz))
    · exact Or.inr (Or.inl hz)
  · exact Or.inl (Or.inl (Or.inr h))
  · rcases hb.ends z h with hz|hz
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (Or.inr hz)

end LeanLibrary.EscapePaths
