module

public import LeanLibrary.ComplexDynamics.RayClock.Clock

/-! RayClock — Patch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

open LeanLibrary.RayDescent LeanLibrary.PrimaryRayPeriod
variable {i j : ℕ} {v : ℂ}

theorem walk_positive (he : ∀ s ∈ Icc (0:ℝ) n, related c (γ s) (γ (s+1)))
    (ht : ∀ s ∈ Icc (n:ℝ) (n+1), 0 < potential c (γ s)) :
    ∀ s ∈ Icc (0:ℝ) n, 0 < potential c (γ s) := by
  have ha (i : ℕ) (hi : i ≤ n) : ∀ s ∈ Icc (i:ℝ) (n+1), 0 < potential c (γ s) := by
    induction hi using Nat.decreasingInduction with
    | self => exact ht
    | of_succ i hi ih =>
      intro s hs
      by_cases hn : (↑(i+1:ℕ):ℝ) ≤ s
      · exact ih s ⟨hn,hs.2⟩
      have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
      have hl : s ≤ n := (le_of_not_ge hn).trans (by push_cast;exact hh)
      apply (he s ⟨(Nat.cast_nonneg _).trans hs.1,hl⟩).positive
      exact ih (s+1) ⟨by push_cast;linarith [hs.1],by linarith⟩
  intro s hs
  exact ha 0 (Nat.zero_le _) s ⟨by simpa using hs.1,by linarith [hs.2]⟩

/-- Conditions on the quotient lift before any clock is chosen. -/
def patch (q n : ℕ) (c u : ℂ) (b : ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 (n+1:ℝ)) ∧ γ 0 = c ∧
    (∀ s ∈ Icc (0:ℝ) n, related c (γ s) (γ (s+1))) ∧
    potential c (γ n) = b ∧ potential c (γ (n+1)) = 2^q*b ∧
    ∀ s ∈ Icc (n:ℝ) (n+1), b ≤ potential c (γ s) ∧ marked c u (γ s)

theorem patch.lift (hp : patch q n c u b) : terminal q n c u b := by
  obtain ⟨γ,hc,h0,he,hb,hb',ht⟩ := hp
  refine ⟨γ,hc,h0,?_,hb,ht⟩
  have hh (s) (hs : s ∈ Icc (n:ℝ) (n+1)) : 0 < potential c (γ s) :=
    lt_of_le_of_lt (Polynomial.dynamicalGreen_nonneg (by simp) _) (ht s hs).2.1
  have hi : ContinuousOn γ (Icc (0:ℝ) n) :=
    hc.mono (Icc_subset_Icc le_rfl (by linarith))
  have hj : ContinuousOn (fun s => γ (s+1)) (Icc (0:ℝ) n) := by
    refine hc.comp (f := fun s => s+1) (by fun_prop) ?_
    intro s hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact synchronize isPreconnected_Icc hi hj (walk_positive he hh) he
    (right_mem_Icc.mpr (Nat.cast_nonneg _)) (by simpa [hb] using hb')

end LeanLibrary.RayClock
