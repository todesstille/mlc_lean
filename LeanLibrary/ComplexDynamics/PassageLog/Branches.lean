module

public import LeanLibrary.ComplexDynamics.PassageCrossing.Result

/-! Logarithm of the cylinder denominator. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageLog
open LeanLibrary.PassageCrossing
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

def den (z : ℂ) := 1 - Complex.exp (-kappa*z)
def gap (z : ℂ) := 1 - Complex.exp (kappa*z)
def phase (z : ℂ) := (Real.pi:ℂ)*I-kappa*z
def lowerLog (z : ℂ) := Complex.log (den z)
def upperLog (z : ℂ) := phase z + Complex.log (gap z)
def branch (z : ℂ) := if 0 ≤ z.im then upperLog z else lowerLog z

theorem phase_im (z : ℂ) : (phase z).im = Real.pi - 2*Real.pi*z.re := by
  simp [phase,kappa,mul_im,mul_re]

theorem half (hx : ‖x‖ ≤ 1) (hne : x ≠ 1) : 0 < (1-x).re := by
  rw [sub_re,one_re]
  by_contra! h
  have hr : x.re = 1 :=
    le_antisymm ((le_abs_self _).trans ((abs_re_le_norm _).trans hx)) (by linarith)
  have he := Complex.sq_norm x
  rw [normSq_apply,hr] at he
  have hi : x.im = 0 := by nlinarith [norm_nonneg x]
  exact hne (Complex.ext hr hi)

theorem upper_pos (hx : x ∈ cutRegion) (hi : 0 ≤ x.im) : 0 < (gap x).re := by
  apply half
  · rw [norm_exp,Real.exp_le_one_iff]
    simp only [kappa,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_im,I_re,I_im]
    nlinarith [Real.pi_pos]
  intro h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  have ht : kappa ≠ 0 := by unfold kappa; exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hh : x = (n:ℂ) := mul_left_cancel₀ ht (hn.trans (mul_comm _ _))
  rw [hh] at hx
  have hg := hx (intCast_im _)
  rw [intCast_re] at hg
  have hc : 0 < n := by exact_mod_cast hg.1
  have hd : n < 1 := by exact_mod_cast hg.2
  omega

theorem lower_pos (hx : x ∈ cutRegion) (hi : x.im ≤ 0) : 0 < (den x).re := by
  apply half
  · rw [norm_exp,Real.exp_le_one_iff]
    simp only [kappa,neg_mul,neg_re,mul_re,re_ofNat,ofReal_re,im_ofNat,ofReal_im,mul_im,I_re,I_im]
    nlinarith [Real.pi_pos]
  intro he
  rw [neg_mul,Complex.exp_neg,inv_eq_one] at he
  have hr := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_exp,norm_one,Real.exp_eq_one_iff,kappa,mul_re,re_ofNat,ofReal_re,im_ofNat,
    ofReal_im,mul_im,I_re,I_im] at hr
  have hy : 0 ≤ x.im := by nlinarith [Real.pi_pos]
  have h := upper_pos hx hy
  rw [gap, he,sub_self,zero_re] at h
  exact (lt_irrefl _ h)

end LeanLibrary.PassageLog
