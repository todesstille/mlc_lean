module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Segment
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Oscillation
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Cancellation
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Product
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Displacement
public import LeanLibrary.ComplexDynamics.SecondMultiplier.LogRange
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Base
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Holomorphic
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Derivative
public import LeanLibrary.ComplexDynamics.SecondMultiplier.Along

public section
noncomputable section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

variable {h : ℂ → ℂ} {l a d : ℂ}

theorem second_estimate (hh : h ∈ baseClass) (hl : l ∈ window) :
    ‖second h l - (2-l)‖ ≤ errorConstant * ‖l-1‖^2 := by
  have hs := source_data hh hl
  have hx : ‖source h l‖ ≤ 1/4 :=
    (mem_ball_zero_iff.mp hs.range).le.trans (by norm_num [radius])
  rw [multiplier_error hh hl]
  exact error_size (window_bounds hl).2.2.1 hs.upper
    (endpoint_estimate (slope_analytic (base_data hh)).1 hx
      (fun _ hz => endpoint_oscillation hh hx hz))

theorem second_slit (hh : h ∈ baseClass) (hl : l ∈ window) :
    second h l ∈ Complex.slitPlane :=
  (log_disk hl (second_size hh hl)).2

/-- At the collision the derivative needs no regularity of the variation
of the base map. The estimate is uniform over the whole class. -/
theorem derivative_along {H : ℂ → ℂ → ℂ} {L : ℂ → ℂ}
    (hl : HasDerivAt L d a) (h0 : L a = 1) (hh : ∀ᶠ z in 𝓝 a, H z ∈ baseClass) :
    HasDerivAt (fun z => second (H z) (L z)) (-d) a := by
  have ht : ∀ᶠ z in 𝓝 a, L z ∈ window := by
    apply hl.continuousAt.eventually
    change window ∈ 𝓝 (L a)
    rw [h0]
    exact ball_mem_nhds _ (by norm_num [radius])
  have he : ∀ᶠ z in 𝓝 a, ‖second (H z) (L z) - (2-L z)‖ ≤ errorConstant * ‖L z-1‖^2 := by
    filter_upwards [hh,ht] with z hz ht'
    exact second_estimate hz ht'
  obtain ⟨B,hB⟩ := quadratic_along (f := fun z => second (H z) (L z))
    (g := fun z => 2 - L z) (C := errorConstant) (by norm_num [errorConstant]) hl h0 he
  exact quadratic_derivative (hl.const_sub 2) hB

theorem derivative_one (hh : h ∈ baseClass) : deriv (second h) 1 = -1 :=
  (derivative_along (H := fun _ => h) (hasDerivAt_id' (1 : ℂ)) rfl
    (Eventually.of_forall fun _ => hh)).deriv

end LeanLibrary.SecondMultiplier
