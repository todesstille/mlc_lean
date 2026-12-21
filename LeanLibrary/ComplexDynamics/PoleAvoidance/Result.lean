module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Distance
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Pole
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Logarithm
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Product
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Near
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Close
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Bound
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Domain
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Monotone
public import LeanLibrary.ComplexDynamics.PoleAvoidance.Translation

public section
noncomputable section

namespace LeanLibrary.PoleAvoidance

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

variable {h : ℂ → ℂ} {a s w : ℂ} {δ : ℝ}

theorem projection_small (ha : a ≠ 0) (hd : 0 < δ) (hu : ‖a‖ ≤ δ/240)
    (hs : ‖s‖ ≤ 60 * ‖a‖) (hw : w ∈ theta a (exclusion δ)) :
    w ∈ regularSet a ∧ ‖tau a s w‖ < δ := by
  have he : 0 < exclusion δ := div_pos (by norm_num) hd
  have hr := pole_avoided ha he (theta_distance hw)
  refine ⟨hr,?_⟩
  by_contra! hbig
  have hb := large_projection hd hs hr hbig
  obtain ⟨n,hn⟩ := logarithm_sheet (w := w) ha
  have ht := distance_product hn (factor_close hd hu hb)
  exact (theta_distance hw n).not_gt (near_period ha hd hb ht)

theorem lift_on_theta (hi : Input h a) (hd : 0 < δ) (hb : δ ≤ radius/4)
    (hu : ‖a‖ ≤ δ/240) : IsLift h a (theta a (exclusion δ)) :=
  restrict_lift (cylinder_lift hi) (theta_domain hb
    (fun _ hw => projection_small hi.nonzero hd hu hi.upper hw))

end LeanLibrary.PoleAvoidance
