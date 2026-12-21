module

public import LeanLibrary.ComplexDynamics.ChildLift.Lift

/-! ChildLift — Analytic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildLift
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

theorem scale (L : Lift s A Y Z) (hz : z ∈ A) :
    Complex.exp (factor s * Z z) = Y z / criticalValue := by
  rw [← L.projects z hz,liftPoint,mul_div_cancel_left₀ _
    (by norm_num [criticalValue] : criticalValue ≠ 0)]
  rfl

theorem relative (L : Lift s A Y Z) (hz : z ∈ A) (hx : x ∈ A) :
    Complex.exp (factor s * (Z z-Z x)) = Y z / Y x := by
  rw [mul_sub,Complex.exp_sub,scale L hz,scale L hx,div_div_div_cancel_right₀
    (by norm_num [criticalValue] : criticalValue ≠ 0)]

theorem unique (L : Lift s A Y Z) (K : Lift s A Y W) (ha : IsPreconnected A)
    (h1 : (1:ℂ) ∈ A) : EqOn Z W A := by
  have hc : ContinuousOn (fun z => factor s * (Z z - W z)) A :=
    continuousOn_const.mul (L.cont.sub K.cont)
  have he (z : ℂ) (hz : z ∈ A) : Complex.exp (factor s * (Z z - W z)) = 1 := by
    rw [mul_sub,Complex.exp_sub,show Complex.exp (factor s * Z z) =
      Complex.exp (factor s * W z) from (scale L hz).trans (scale K hz).symm,
      div_self (Complex.exp_ne_zero _)]
  intro z hz
  have hh := Complex.isCoveringMap_exp.constOn_of_comp ha hc
    (fun z hz y hy => Subtype.ext ((he z hz).trans (he y hy).symm)) hz h1
  rw [L.mark,K.mark,sub_self] at hh
  exact sub_eq_zero.mp (mul_left_cancel₀ (nonzero L.sign) hh)

theorem lift_analytic (L : Lift s A Y Z) (hc : AnalyticOnNhd ℂ Y A) :
    AnalyticOn ℂ Z A := by
  intro x hx
  have hn : Y x ≠ 0 := by
    rw [← L.projects x hx]
    exact mul_ne_zero (by norm_num [criticalValue]) (Complex.exp_ne_zero _)
  have he : AnalyticAt ℂ (fun z => Y z / Y x) x := (hc x hx).div_const
  have ht := he.clog
    (by simp [div_self hn])
  have ha : AnalyticAt ℂ (fun z => Complex.log (Y z/Y x) / factor s + Z x) x :=
    ht.div_const.add analyticAt_const
  have hc' : ContinuousWithinAt (fun z => factor s * (Z z-Z x)) A x :=
    continuousWithinAt_const.mul ((L.cont x hx).sub continuousWithinAt_const)
  apply ha.analyticWithinAt.congr_of_eventuallyEq _ (by simp [div_self hn])
  have hb : ‖factor s * (Z x-Z x)‖ < 3 := by simp
  filter_upwards [self_mem_nhdsWithin,hc'.norm (gt_mem_nhds hb)] with z hz ht'
  have hu := abs_lt.mp ((abs_im_le_norm _).trans_lt
    (lt_trans (show ‖factor s * (Z z-Z x)‖ < 3 from ht') Real.pi_gt_three))
  rw [← relative L hz hx,Complex.log_exp hu.1 hu.2.le,
    mul_div_cancel_left₀ _ (nonzero L.sign),sub_add_cancel]

theorem lift_inj (L : Lift s A Y Z) (hi : InjOn Y A) : InjOn Z A := by
  intro x hx z hz he
  apply hi hx hz
  rw [← L.projects x hx,← L.projects z hz,he]

end LeanLibrary.ChildLift
