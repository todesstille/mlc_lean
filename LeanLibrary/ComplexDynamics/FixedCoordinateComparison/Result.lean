module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Exterior
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Height
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Small
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Allowed
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Select
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Weights
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Sample
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Signs
public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Ends

public section
noncomputable section

namespace LeanLibrary.FixedCoordinateComparison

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
open LeanLibrary.LiftBounds
open LeanLibrary.QuadraticDisplacement
open LeanLibrary.PeriodDrift

variable {b C ε D R t r δ : ℝ}

theorem violation_at_height (hc : 0 < C) (he : 0 < ε) (hb : 0 < b)
    (hi : Input Qzero b)
    (hv : ∀ a : ℝ, 0 < a → a ≤ b → ∀ w : ℂ, w.im = t → Valid D a w) :
    Violation D C ε b t := by
  let w : ℂ := t * Complex.I
  have hw : w.im = t := by simp [w]
  have h1 := hv b hb le_rfl w hw
  have h2 := hv b hb le_rfl (halfShift b w) ((half_height b w).trans hw)
  have hd := quadratic_drift hb hi h2.domain h1.domain
  obtain ⟨a,ha,hab,hgap,v,ht,hv1,hv2,hL⟩ := extract_point hc he hb hd hv
  exact ⟨a,ha,hab,hgap,v,ht,hv1,hv2,comparison_weights hab hc hv1.size hL⟩

theorem violation_far (hr : SmallAngles r) (hc : 0 < C) (he : 0 < ε) (hb : 0 < b)
    (hbr : b < r) (hd : 0 < δ) (hs : δ ≤ radius/4) (hbd : b ≤ δ/240)
    (ht : D < |t|) (het : exclusion δ < |t|) : Violation D C ε b t := by
  apply violation_at_height hc he hb (small_real hr hb hbr).1
  intro a ha hab w hw
  obtain ⟨hi,hn⟩ := small_real hr ha (hab.trans_lt hbr)
  rw [← hw] at ht het
  exact horizontal_valid hi hd hs (hn.le.trans (hab.trans hbd))
    (horizontal_theta ht a) (horizontal_theta het a)

/-- Both fixed-coordinate comparisons fail on the full common exterior,
even with positive real angles and the quadratic base. -/
theorem full_exterior_counterexample (D : ℝ) (hR : 0 < R) (hc : 0 < C) (he : 0 < ε) :
    ∃ b t : ℝ, 0 < b ∧ b < R ∧ 0 < t ∧ Violation D C ε b t ∧ Violation D C ε b (-t) := by
  obtain ⟨r,hr⟩ := angle_radius
  have hd : 0 < radius/4 := by norm_num [radius]
  obtain ⟨b,hb,hbR,hbr,hbd⟩ := pick_angle hr.pos hR hd
  obtain ⟨t,ht,hu,hv,hl,hm⟩ := opposite_heights D (exclusion (radius/4))
  exact ⟨b,t,hb,hbR,ht,violation_far hr hc he hb hbr hd le_rfl hbd hu hv,
    violation_far hr hc he hb hbr hd le_rfl hbd hl hm⟩

end LeanLibrary.FixedCoordinateComparison
