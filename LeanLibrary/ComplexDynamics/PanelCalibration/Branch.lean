module

public import LeanLibrary.ComplexDynamics.PanelCalibration.Ratio

/-! PanelCalibration — Branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCalibration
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

def branch (s b : ℂ) (l : ℕ) (E : Label → ℂ → ℂ) (φ : ℂ → ℂ) (m : ℕ) (x : ℂ) :=
  -kappa * s * (delay s b l E φ x - m)

theorem branch_exp (p : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (hx : x ∈ active b φ) (m : ℕ) :
    Complex.exp (branch s b l E φ m x) = ratio φ b x := by
  obtain ⟨i,w,hw,hc,he,hf⟩ := g.lift_all hx.1 hx.2
  have hc' : Complex.exp (branch s b l E φ m x) = cylinder s w / cylinder s (E i w) := by
    have hh : cylinder s (w - E i w + m - l) = cylinder s (w - E i w) := by
      have hh' : cylinder s (w-E i w+m-l) = cylinder s (w-E i w+m) :=
        (AlignedReturn.cylinder_eq p.sign).mpr (Or.inl ⟨l,rfl⟩)
      rw [hh']
      exact (AlignedReturn.cylinder_eq p.sign).mpr (Or.inr ⟨m,by ring⟩)
    have hr : cylinder s w / cylinder s (E i w) = cylinder s (w-E i w) := by
      unfold cylinder CylinderProjection.factor
      rw [mul_sub,Complex.exp_sub]
    rw [hr,← hh,← he,branch,delay_eq p g hw hc,cylinder,CylinderProjection.factor]
    congr 1
    ring
  apply mul_left_cancel₀ hx.2
  rw [hc',product g.normal,hf,← he,PerturbedAtlas.projection,mul_assoc,mul_div_cancel₀ _
    (show cylinder s (E i w) ≠ 0 from Complex.exp_ne_zero _)]

theorem same_branch (p : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (hb : turn (-b) ∈ FixedPointSplitting.window)
    (hx : x ∈ puncturedLocal) (hy : y ∈ puncturedLocal)
    (hsmall : ‖branch s b l E φ m y‖ < 3) :
    branch s b l E φ m x = Complex.log (ratio φ b x) := by
  let L := fun z => branch s b l E φ m z - Complex.log (ratio φ b z)
  have hc : ContinuousOn L puncturedLocal := by
    intro z hz
    have hd := delay_cont p g (locally_active g.normal hb hz)
    exact (ContinuousAt.sub (continuousAt_const.mul (hd.sub continuousAt_const))
      (ratio_log g.normal hb hz.1).continuousAt).continuousWithinAt
  have he (z : ℂ) (hz : z ∈ puncturedLocal) : Complex.exp (L z) = 1 := by
    have he := branch_exp p g (locally_active g.normal hb hz) m
    have hn : ratio φ b z ≠ 0 := he ▸ Complex.exp_ne_zero _
    unfold L
    rw [Complex.exp_sub,he,Complex.exp_log hn,div_self hn]
  have hl := Complex.isCoveringMap_exp.constOn_of_comp connected hc
    (fun z hz w hw => Subtype.ext ((he z hz).trans (he w hw).symm)) hx hy
  have hu := abs_lt.mp ((abs_im_le_norm _).trans_lt (hsmall.trans Real.pi_gt_three))
  have hg := Complex.log_exp hu.1 hu.2.le
  rw [branch_exp p g (locally_active g.normal hb hy)] at hg
  exact sub_eq_zero.mp (hl.trans (sub_eq_zero.mpr hg.symm))

end LeanLibrary.PanelCalibration
