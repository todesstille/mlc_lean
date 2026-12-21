module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Parameter

@[expose] public section
noncomputable section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

/-- A disk with shrinking neighborhoods of a finite pole set removed.
The first argument of D is the outer radius, the second is the hole scale. -/
structure CutFamily (c : ℂ) (P : Set ℂ) (D : ℝ → ℝ → Set ℂ) : Prop where
  finite : P.Finite
  compact : ∀ R t, 0 < t → IsCompact (D R t)
  avoids : ∀ R t, 0 < t → D R t ⊆ Pᶜ
  inside : ∀ R t, D R t ⊆ closedBall 0 R
  smaller : ∀ R t s, 0 < t → t ≤ s → D R s ⊆ D R t
  outer : ∀ (R : ℝ) (B : Set ℂ), IsCompact B → B ⊆ Pᶜ → B ⊆ closedBall 0 R →
    ∀ᶠ s in 𝓝 (0 : ℝ), B ⊆ D R s
  pull : ∃ K : ℝ, 0 < K ∧ ∀ R t L : ℝ, 0 < t → K ≤ L →
    quadraticMap c ⁻¹' closedBall 0 R ⊆ closedBall 0 R →
    IsCompact (quadraticMap c ⁻¹' D R (t + L*t^2)) ∧
    quadraticMap c ⁻¹' D R (t + L*t^2) ⊆ D R t
  layer : ∃ A : ℝ, ∀ R t s : ℝ, 0 < t → t ≤ s →
    volume.real (D R t \ D R s) ≤ (s^2 - t^2) * A

/-- Uniform growth compatible with at most double poles. -/
def Growth (D : ℝ → ℝ → Set ℂ) (H : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R t : ℝ, 0 < t → t ≤ 1 → ∀ w ∈ D R t, ‖H w‖ ≤ C / t^2

def cycleCut (p : ℕ) (z d : ℕ → ℂ) := cut p z (fun i => ‖d i‖)

def jointCut (D E : ℝ → ℝ → Set ℂ) (R t : ℝ) := D R t ∩ E R t

end LeanLibrary.PairedContraction
