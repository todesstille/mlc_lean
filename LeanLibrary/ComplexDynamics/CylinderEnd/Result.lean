module

public import LeanLibrary.ComplexDynamics.CylinderEnd.Regularity

/-! The three-panel diagram with the entire selected end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderEnd

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable (d : Charts f S A j g G H) (hs : Sign s) (hr : Repelling f g Ψ) {i k : Label}

/-- The nonzero cylinder image, before the final normalization. -/
def shadow (j g G H Ψ : ℂ → ℂ) (s : ℂ) (i : Label) (w : ℂ) :=
  cylinder s (Ψ (lift j g G H s i w))

theorem shadow_ne (w : ℂ) : shadow j g G H Ψ s i w ≠ 0 := Complex.exp_ne_zero _

include d hs hr in
theorem continuous_shadow (i : Label) : ContinuousOn (shadow j g G H Ψ s i) (cell s i) :=
  (show Continuous (cylinder s) from continuous_iff_continuousAt.mpr
    (fun _ => analytic_cylinder.continuousAt)).comp_continuousOn
    (hr.analytic.continuousOn.comp (continuous_lift d hs i) (fun _ hw => lift_mem d hs hw))

include d hs hr in
theorem analytic_shadow (i : Label) : AnalyticOnNhd ℂ (shadow j g G H Ψ s i) (inside s i) :=
  fun _ hw => analytic_cylinder.comp ((hr.analytic _ (lift_mem d hs (inside_cell hw))).comp
    (analytic_lift d hs i _ hw))

include d hs hr in
theorem all_panels (hw : w ∈ cell s i) (hv : v ∈ cell s k)
    (hi : 1 + panel s i w ∈ slitPlane) (hk : 1 + panel s k v ∈ slitPlane) :
    shadow j g G H Ψ s i w = shadow j g G H Ψ s k v ↔ panel s i w = panel s k v := by
  rw [shadow,shadow,cylinder_return hs d.inverse.branch hr
    (lift_mem d hs hw) (lift_mem d hs hv),full_shifts d hs hw hv,full_shifts d hs hv hw,
    across_symm hs hw.1 hv.1 i k hi hk]
  unfold Identified
  have he : w = v ∧ Same k i v ↔ v = w ∧ Same i k w := by
    by_cases h : w = v
    · subst v
      rw [← at_level hs hw.1 k i,← at_level hs hw.1 i k,eq_comm (a := panel _ k _)]
    simp [h,Ne.symm h]
  rw [he];tauto

end LeanLibrary.CylinderEnd
