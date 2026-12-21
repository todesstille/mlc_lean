module

public import LeanLibrary.ComplexDynamics.HighContraction.Cauchy
public import LeanLibrary.ComplexDynamics.HighContraction.Near
public import LeanLibrary.ComplexDynamics.HighContraction.Real
public import LeanLibrary.ComplexDynamics.HighContraction.Step
public import LeanLibrary.ComplexDynamics.HighContraction.Initial
public import LeanLibrary.ComplexDynamics.HighContraction.Normalize
public import LeanLibrary.ComplexDynamics.HighContraction.Limit

public section
noncomputable section

namespace LeanLibrary.HighContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants

variable {g f : ℂ → ℂ} {c z : ℂ} {F : ℕ → ℂ → ℂ}

theorem lower_high_real (ha : AnalyticOnNhd ℂ g unitBall)
    (hb : ∀ w ∈ unitBall, ‖g w‖ ≤ 4) (hs : realStart (g 0)) (hz : z ∈ seedDisk) :
    3/4 ≤ (g z).re :=
  high_real hz hs (high_close ha (fun _ hw => high_cauchy ha hb hw) hz)

theorem high_neighbors (h : HighChain c F) (n : ℕ) :
    ∀ z ∈ seedDisk, ‖F (n+1) z - F n z‖ ≤ neighborBound n := by
  induction n with
  | zero =>
    intro z hz
    have hu := (seed_invariant hz).1
    exact high_first_diff ((h.valid 1).bounded z hu) ((h.valid 0).bounded z hu)
  | succ n ih =>
    intro z hz
    have hu := (seed_invariant hz).1
    have hr := fun i => lower_high_real (h.valid i).analytic (h.valid i).bounded (h.valid i).start hz
    exact high_difference (h.step (n+1) z hu) (h.step n z hu) (hr _) (hr _)
      (ih _ (step_seed hz (step_norm c z)))

theorem seed_uniqueness (h : HighSeries c f) (k : HighSeries c g) :
    EqOn f g seedDisk := by
  have he (n : ℕ) : ∀ z ∈ seedDisk, ‖f z - g z‖ ≤ neighborBound n := by
    induction n with
    | zero =>
      intro z hz
      have hu := (seed_invariant hz).1
      exact high_first_diff (h.bound z hu) (k.bound z hu)
    | succ n ih =>
      intro z hz
      have hu := (seed_invariant hz).1
      exact high_difference (h.equation z hu) (k.equation z hu)
        (lower_high_real h.analytic h.bound (high_start_one h.normalized) hz)
        (lower_high_real k.analytic k.bound (high_start_one k.normalized) hz)
        (ih _ (step_seed hz (step_norm c z)))
  exact fun z hz => zero_difference (fun n => he n z hz)

end LeanLibrary.HighContraction
