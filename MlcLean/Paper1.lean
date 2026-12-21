module

public import LeanLibrary.ComplexDynamics.EscapePaths.Angles
public import LeanLibrary.ComplexDynamics.PreprintInputs.First

/-!
# Part I · Shrinking satellite copies with growing denominators

The first angle has index 0. For a sequence of denominators `q` and signs
`positive`, the level `i` locus is the full copy after `i+1` attachments.
The main theorem constructs the chain. No analytic input is supplied by the caller.
-/

public section
noncomputable section

namespace MlcLean.Paper1

open Complex Filter Metric Set Topology
open LeanLibrary
open LeanLibrary.SatellitePlanes LeanLibrary.EscapePaths
open LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.ReadingPhysicalMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.Tuning LeanLibrary.CompactSides

/-- Theorem A and the pointwise local connectivity conclusion, including
an arbitrary fixed preliminary tuning. The sign of each angle is free. -/
theorem main (q : ℕ → ℕ) (positive : ℕ → Bool) (hq : ∀ i, 1 < q i)
    (hg : Tendsto q atTop atTop) (hm : ∀ᶠ i in atTop, q i ≤ q (i+1)) :
    let S := (signedPlane q positive hq).sectors
    Tendsto (fun n => diam (levelLocus S n)) atTop (𝓝 0) ∧
    (∃ c, (⋂ n, levelLocus S n) = {c} ∧ ConnectedAtPoint mandelbrotSet c) ∧
    ∀ W : Root, let X := fun k => (W.tune (towerRoot S k)).locus
                Tendsto (fun k => diam (X k)) atTop (𝓝 0) ∧
                  ∃ c, (⋂ k, X k) = {c} ∧ ConnectedAtPoint mandelbrotSet c :=
  signed_copies q positive hq hg hm

/-- The finite criterion. Its initial radius bound is imposed only at
the chosen cut. The fixed-height input for comparison is proved here. -/
theorem finiteCriterion :
    ∃ A : System, ∀ {P : Plane} {n b d : ℕ}, Valid A P n →
      2 ≤ d → b+d ≤ n → Seed A P b d n → (∀ i < b, bill P d i ≤ A.δ) →
      ∃ s, Estimates P.sectors n s A.R A.E A.t ∧
        P.rad 0 d n ≤ A.B / P.q d ∧
        P.X 0 n ⊆ closedBall (P.root (d-1)) (68*s d*(A.B/P.q d)) ∧
        diam (P.X 0 n) ≤ 136*s d*(A.B/P.q d) :=
  PreprintInputs.finite_criterion (fixed_start 1 one_pos)

export LeanLibrary.EscapePaths (first_paper linear_copies example_one_third
  fixed_size fixed_start block_comparison)

end MlcLean.Paper1
