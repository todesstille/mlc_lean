module

public import LeanLibrary.ComplexDynamics.LiftBounds.Interior
public import LeanLibrary.ComplexDynamics.LiftBounds.Cauchy
public import LeanLibrary.ComplexDynamics.LiftBounds.Chord
public import LeanLibrary.ComplexDynamics.LiftBounds.Constants
public import LeanLibrary.ComplexDynamics.LiftBounds.Prefactor
public import LeanLibrary.ComplexDynamics.LiftBounds.Derivative
public import LeanLibrary.ComplexDynamics.LiftBounds.Product
public import LeanLibrary.ComplexDynamics.LiftBounds.Top
public import LeanLibrary.ComplexDynamics.LiftBounds.Bottom
public import LeanLibrary.ComplexDynamics.LiftBounds.Quarter

public section
noncomputable section

namespace LeanLibrary.LiftBounds

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance

variable {h : ℂ → ℂ} {a w : ℂ} {δ : ℝ}

theorem simultaneous (hi : Input h a) (hw : w ∈ regularSet a)
    (ht : tau a (fixedPt h a) w ∈ inner) (hs : fixedPt h a ∈ inner) :
    EndEstimates h a w endBound := by
  have ha := increment_analytic hi
  have hb : ∀ z ∈ inner, ‖deriv (increment h a) z‖ ≤ cauchyBound :=
    fun _ hz => derivative_bound ha (fun _ hx => increment_bounded hi hx) hz
  have hL := inner_lipschitz ha inner_subset.1 hb (y := tau a (fixedPt h a) w)
    inner_subset.2.1 ht
  have hR := inner_lipschitz ha inner_subset.1 hb hs ht
  have hd := derivative_ends (hb _ ht) (prefactor_bound hi)
    (inner_subset.2.2 _ ht) (inner_subset.2.2 _ hs)
  have he : w ∈ liftDomain h a := ⟨hw,inner_subset.1 ht⟩
  rw [← lift_derivative hi he] at hd
  exact ⟨increment_top (increment_ends hi).1 hL end_constants.2.1,
    increment_bottom (increment_ends hi).2 hR end_constants.2.1,hd.1,hd.2⟩

theorem uniform_lift (hi : Input h a) (hd : 0 < δ) (hr : δ ≤ radius/8)
    (hc : endBound * δ ≤ 1/4) (hu : ‖a‖ ≤ δ/240) :
    IsLift h a (theta a (exclusion δ)) ∧ ∀ w ∈ theta a (exclusion δ),
      EndEstimates h a w endBound ∧ ‖liftMap h a w - (w+1)‖ ≤ 1/4 ∧
        ‖deriv (liftMap h a) w - 1‖ ≤ 1/4 := by
  refine ⟨lift_on_theta hi hd (by linarith) hu,?_⟩
  intro v hv
  obtain ⟨hm,ht⟩ := projection_small hi.nonzero hd hu hi.upper hv
  have hs : fixedPt h a ∈ inner :=
    mem_closedBall_zero_iff.mpr (by linarith [hi.upper])
  have he := simultaneous hi hm (mem_closedBall_zero_iff.mpr (ht.le.trans hr)) hs
  exact ⟨he,quarter_pair he end_constants.2.2 hc ht⟩

/-- Cheraghi–Shishikura 3.12 for the explicit logarithmic lift on the
pole-free domain. Both end estimates hold on the entire domain. -/
theorem lemma_3_12 :
    ∃ r D C : ℝ, 0 < r ∧ 0 < D ∧ 0 < C ∧
      ∀ h ∈ baseClass, ∀ a ∈ ball (0 : ℂ) r, a ≠ 0 →
      IsLift h a (theta a D) ∧ ∀ w ∈ theta a D, EndEstimates h a w C ∧
        ‖liftMap h a w - (w+1)‖ ≤ 1/4 ∧ ‖deriv (liftMap h a) w - 1‖ ≤ 1/4 := by
  obtain ⟨r,hr⟩ := angle_radius
  let δ : ℝ := 1/100000000000000
  have hd : 0 < δ := by norm_num [δ]
  have hc : endBound * δ ≤ 1/4 := by norm_num [δ,endBound,cauchyBound]
  have hb : δ ≤ radius/8 := by norm_num [δ,radius]
  refine ⟨min r (δ/240),exclusion δ,endBound,
    lt_min hr.pos (by positivity),div_pos (by norm_num) hd,end_constants.2.2,?_⟩
  intro f hf t ht hn
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp ht)
  exact uniform_lift (from_angles hr hf (mem_ball_zero_iff.mpr h1) hn) hd hb hc h2.le

end LeanLibrary.LiftBounds
