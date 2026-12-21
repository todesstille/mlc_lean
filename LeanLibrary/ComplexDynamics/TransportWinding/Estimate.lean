module

public import LeanLibrary.ComplexDynamics.PassageLog.Result

/-! Logarithmic comparison through finitely many physical iterates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransportWinding
open LeanLibrary.PassageLog
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

theorem slope_lipschitz (hh : h ∈ baseClass) (hx : ‖x‖ ≤ 1/5) (hz : ‖z‖ ≤ 1/5) :
    ‖slopeMap h x-slopeMap h z‖ ≤ 6000*‖x-z‖ := by
  have ha := (slope_analytic (base_data hh)).1
  have hc : closedBall (0:ℂ) (1/5) ⊆ ball 0 (1/2) := closedBall_subset_ball (by norm_num)
  refine (convex_closedBall (0:ℂ) (1/5)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => (ha _ (hc hw)).differentiableAt) ?_
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hx)
  intro w hw
  have hm : closedBall w (1/4) ⊆ ball (0:ℂ) (1/2) := by
    intro u hu
    exact mem_ball.mpr (by linarith [dist_triangle u w 0,mem_closedBall.mp hu,mem_closedBall.mp hw])
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    (ha.differentiableOn.diffContOnCl_ball hm)
    (fun _ hu => bound_quotient hh (hm (sphere_subset_closedBall hu)))).trans (by norm_num)

/-- A relative estimate valid also when the reference point tends to zero. -/
theorem reference_lower (hh : h ∈ baseClass) (hl : Reference h Z) (hw : w ∈ target) :
    1/36 ≤ ‖slopeMap h (Z w)‖ := by
  have ha : w+1 ∈ target := by simpa using nat_target hw 1
  have ht := (hl.ends _ ha).1
  have hc : ‖Z w‖ ≤ 36*‖Z (w+1)‖ := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1+‖w‖ by positivity)
    have hu := norm_add_le w 1
    rw [norm_one] at hu
    linarith [(hl.ends w hw).2,
      mul_le_mul_of_nonneg_left (show 1+‖w+1‖ ≤ 2*(1+‖w‖) by linarith [norm_nonneg w])
        (norm_nonneg (Z (w+1)))]
  rw [← hl.add w hw,← slope_product (base_data hh),norm_mul] at hc
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hl.small w hw).1)
  linarith

def multiplierAt (h : ℂ → ℂ) (b x : ℂ) := b*slopeMap h (b*x)

theorem estimate (hh : h ∈ baseClass) (hl : Reference h Z) (hw : w ∈ target)
    (hb : ‖b-1‖ < allowance) (hx : ‖x-Z w‖ < allowance) :
    ‖multiplierAt h b x / slopeMap h (Z w) - 1‖ < 1/2 ∧
    1/72 ≤ ‖multiplierAt h b x‖ ∧ ‖multiplierAt h b x‖ ≤ 2600 := by
  have he := NormalizedTransit.rotated (hl.safe w hw) hb hx
  have ht := (hl.safe w hw).near he
  have hd := slope_lipschitz hh ht (by linarith [(hl.small w hw).2] : ‖Z w‖ ≤ 1/5)
  have hc := bound_quotient hh (mem_ball_zero_iff.mpr (by linarith : ‖b*x‖ < 1/2))
  have hl' := bound_quotient hh (mem_ball_zero_iff.mpr
    (by linarith [(hl.small w hw).2] : ‖Z w‖ < 1/2))
  have hz := reference_lower hh hl hw
  have hu : ‖multiplierAt h b x - slopeMap h (Z w)‖ < 1/100 := by
    rw [multiplierAt,show b*slopeMap h (b*x) - slopeMap h (Z w) =
        (b-1)*slopeMap h (b*x)+(slopeMap h (b*x)-slopeMap h (Z w)) by ring]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul]
    rw [mem_ball,dist_eq_norm,rad] at he
    unfold allowance rad at hb
    linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (b-1))]
  have ht' : 0 < ‖slopeMap h (Z w)‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp ht'),norm_div,div_lt_iff₀ ht']
  have hs := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hu.le)
  exact ⟨by linarith, by linarith, by linarith⟩

end LeanLibrary.TransportWinding
