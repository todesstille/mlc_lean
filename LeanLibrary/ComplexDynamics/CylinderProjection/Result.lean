module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Period
public import LeanLibrary.ComplexDynamics.CylinderProjection.Pole
public import LeanLibrary.ComplexDynamics.CylinderProjection.Image
public import LeanLibrary.ComplexDynamics.CylinderProjection.Inverse
public import LeanLibrary.ComplexDynamics.CylinderProjection.Fibers
public import LeanLibrary.ComplexDynamics.CylinderProjection.Holomorphic
public import LeanLibrary.ComplexDynamics.CylinderProjection.Derivative
public import LeanLibrary.ComplexDynamics.CylinderProjection.Scale
public import LeanLibrary.ComplexDynamics.CylinderProjection.Signs
public import LeanLibrary.ComplexDynamics.CylinderProjection.Upper
public import LeanLibrary.ComplexDynamics.CylinderProjection.Lower

public section
noncomputable section

namespace LeanLibrary.CylinderProjection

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

variable {a s v w : ℂ}

theorem projection (ha : a ≠ 0) (hs : s ≠ 0) :
    tau a s '' regularSet a = punctures s :=
  Set.Subset.antisymm (tau_maps hs).image_subset (tau_onto ha hs)

theorem deck (ha : a ≠ 0) (hs : s ≠ 0) (hv : v ∈ regularSet a) (hw : w ∈ regularSet a) :
    tau a s v = tau a s w ↔ ∃ n : ℤ, v = w + n/a :=
  (tau_fiber hs hv hw).trans (factor_eq ha)

theorem period (ha : a ≠ 0) (s w : ℂ) : tau a s (w + a⁻¹) = tau a s w := by
  have he : factor a (w + a⁻¹) = factor a w :=
    (factor_eq ha).mpr ⟨1,by simp⟩
  simp only [tau,he]

theorem tau_regular (ha : a ≠ 0) (hs : s ≠ 0) (hw : w ∈ regularSet a) :
    deriv (tau a s) w ≠ 0 := by
  obtain ⟨hz,hn⟩ := tau_maps hs hw
  rw [(tau_derivative hs hw).deriv]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero kappa_size.2.2 ha) hs) hz)
    (sub_ne_zero.mpr hn.symm)

/-- Cheraghi–Shishikura 3.11, with the same absolute constant on both ends. -/
theorem lemma_3_11 {r : ℝ} {h : ℂ → ℂ} (hr : SmallAngles r)
    (hh : h ∈ baseClass) (ha : a ∈ ball (0 : ℂ) r) (w : ℂ) :
    (0 < (a*w).im → w ∈ regularSet a ∧
      ‖tau a (fixedPt h a) w‖ ≤ 60 * ‖a‖ / (endScale a w - 1)) ∧
    ((a*w).im < 0 → w ∈ regularSet a ∧
      ‖tau a (fixedPt h a) w - fixedPt h a‖ ≤
        60 * ‖a‖ * endScale a w / (1 - endScale a w)) :=
  ⟨fun ht => tau_upper (point_size hr hh ha).2 (factor_size a w) ((end_signs a w).1 ht),
    fun ht => tau_lower (point_size hr hh ha).2 (factor_size a w) ((end_signs a w).2 ht)⟩

end LeanLibrary.CylinderProjection
