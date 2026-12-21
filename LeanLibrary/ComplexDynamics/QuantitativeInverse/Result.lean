module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Cauchy
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Variation
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Control
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Linear
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Comparison
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Injective
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Regular
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Open
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Compact
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Cover
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Choice
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Holomorphic

public section
noncomputable section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

variable {v h : ℂ → ℂ} {r : ℝ} {x y : ℂ}

theorem secant_bounds (h : Controlled v r) : Secants v r :=
  fun _ hx _ hy => compare_secant h.lower h.upper (linear_error h hx hy)

theorem inverse_disk (h : Controlled v r) : InverseDisk v (localInv v r) r := by
  have hs := secant_bounds h
  have hi := secant_injective hs
  have hn : ∀ z ∈ closedBall (0 : ℂ) r, deriv v z ≠ 0 := by
    intro z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (deriv_separation h hz).1)
  have hc := cover_image h.pos (image_open h hn) (closure_bound h hs)
  obtain ⟨hl,hr,hm⟩ := chosen_inverse hi hc
  exact ⟨hs,hi,hn,hl,hr,hm,analytic_inverse h hn hl hc⟩

theorem derivative_variation (hh : h ∈ baseClass)
    (hx : x ∈ closedBall (0 : ℂ) (1/4)) (hy : y ∈ closedBall (0 : ℂ) (1/4)) :
    ‖deriv (slopeMap h) y - deriv (slopeMap h) x‖ ≤ 200000 * ‖y-x‖ := by
  have ha := (slope_analytic (base_data hh)).1
  exact slope_variation ha (fun _ hz => second_bound ha (fun _ ht => bound_quotient hh ht) hz) hx hy

theorem slope_control (hh : h ∈ baseClass) : Controlled (slopeMap h) radius :=
  make_control (slope_analytic (base_data hh)).1 (coefficient_bounds hh)
    (fun _ hy => derivative_variation hh (mem_closedBall_self (by norm_num)) hy)

theorem slope_inverse (hh : h ∈ baseClass) :
    InverseDisk (slopeMap h) (localInv (slopeMap h) radius) radius :=
  inverse_disk (slope_control hh)

end LeanLibrary.QuantitativeInverse
