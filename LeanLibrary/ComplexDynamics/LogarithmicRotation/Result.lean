module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Constant
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Turn
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Size
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Radius
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Displacement
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Twist
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Logarithm
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Return
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Joint
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Branch
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Jet
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.ConstantBase

public section
noncomputable section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

variable {H : Family} {h : ℂ → ℂ} {a : ℂ} {r : ℝ}

theorem angle_radius : ∃ r : ℝ, SmallAngles r :=
  common_angles turn_jet.2.1 (turn_jet.1 0 (mem_univ _)).continuousAt
    (turn_comparison ⟨kappa_size.1,kappa_size.2.1⟩ turn_jet.2.1 turn_jet.2.2)

theorem beta_estimate (hr : SmallAngles r) (hh : h ∈ baseClass) (ha : a ∈ ball (0 : ℂ) r) :
    ‖beta h a‖ ≤ 240 * ‖a‖ := by
  have hb := second_size hh (hr.range ha)
  have he := logarithm_bound (log_disk (hr.range ha) hb).1 kappa_size.1
  unfold beta
  linarith [hr.upper a ha]

theorem beta_data (hr : SmallAngles r) (hh : HolomorphicBase H r) :
    AnalyticOnNhd ℂ (betaFamily H) (ball 0 r) ∧ betaFamily H 0 = 0 ∧
    HasDerivAt (betaFamily H) (-1) 0 ∧
    ∀ a ∈ ball (0 : ℂ) r, ‖betaFamily H a‖ ≤ 240 * ‖a‖ := by
  have hv := turn_varies hr hh turn_jet.1
  obtain ⟨hm,hd⟩ := mult_jet hv (mem_ball_self hr.pos) turn_jet.2.1 turn_jet.2.2
  obtain ⟨hz,hb⟩ := beta_jet kappa_size.2.2 hm hd
  exact ⟨analytic_beta hv,hz,hb,fun _ ha => beta_estimate hr (hh.base _ ha) ha⟩

/-- Uniform fixed point separation (Cheraghi–Shishikura, (14)) and
the normalized logarithm of its multiplier. -/
theorem rotation_data (hr : SmallAngles r) (hh : h ∈ baseClass)
    (ha : a ∈ ball (0 : ℂ) r) (hne : a ≠ 0) :
    ‖a‖ / 60 ≤ ‖fixedPt h a‖ ∧ ‖fixedPt h a‖ ≤ 60 * ‖a‖ ∧
    fixedPt h a ≠ 0 ∧ twist h (turn a) (fixedPt h a) = fixedPt h a ∧
    deriv (twist h (turn a)) (fixedPt h a) = turn (beta h a) ∧ turn (beta h a) ≠ 1 := by
  have hl := hr.range ha
  have hs := source_data hh hl
  have hk := (window_bounds hl).1
  obtain ⟨hn,_,hd⟩ := simple_pair hh hl (nontrivial_turn hr ha hne)
  obtain ⟨hx,hy⟩ := point_size hr hh ha
  have he := turn_of_beta hh hl kappa_size.2.2
  exact ⟨hx,hy,hn,sigma_fixed hh hk hs (sigma_germ hs hk).2,he.symm,he.trans_ne hd⟩

end LeanLibrary.LogarithmicRotation
