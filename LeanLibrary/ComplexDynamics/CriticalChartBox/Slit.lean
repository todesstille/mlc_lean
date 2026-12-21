module

public import LeanLibrary.ComplexDynamics.CriticalChartStep.Result

/-! The signed witness and principal chart on a critical box. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartBox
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

theorem slit_wing {e : ℂ} (hd : Direction e) (hw : w ∈ wing e)
    (ht : ‖z*w+4‖ ≤ 3) : z / criticalValue ∈ slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff] at hn
  push Not at hn
  have hh : 0 ≤ z.re ∧ z.im = 0 := by
    norm_num [criticalValue,Complex.div_re,Complex.div_im,normSq_apply] at hn
    constructor <;> linarith [hn.1,hn.2]
  have hv : 23.38 ≤ (w * conj e).re := wing_deep hd hw
  have hb := Complex.re_le_norm ((z*w+4) * conj e)
  rw [norm_mul,Complex.norm_conj,hd.unit,mul_one,add_mul,mul_assoc,add_re,
    mul_re,hh.2,zero_mul,sub_zero] at hb
  have hx : ((4:ℂ)*conj e).re = 4*e.re := by simp
  rw [hx] at hb
  nlinarith [hd.lo]

theorem avoids_slit (hj : Inverse g j) (hw : w ∈ target)
    (hd : ‖Y w - physical j w‖ * ‖j w‖ ≤ 3) : clean Y w := by
  rw [← norm_mul,sub_mul,MarkedStrip.physical,div_mul_cancel₀ _ (inverse_nonzero hj hw),sub_neg_eq_add] at hd
  rcases hj.maps hw with h|h
  · exact slit_wing upper_direction h hd
  · exact slit_wing lower_direction h hd

theorem close_clean (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target)
    (hc : ‖Y w - physical j w‖ ≤ ε) (he : ε*(27+18*‖w-1‖) ≤ 3) :
    clean Y w := by
  have hh := AttractingSector.inverse_chord hg hj hw one_mem
  rw [AttractingSector.normalize hg hj] at hh
  have hu : ‖j w‖ ≤ 27+18*‖w-1‖ := by
    have ht := norm_sub_norm_le (j w) (27:ℂ)
    rw [norm_ofNat] at ht
    linarith [norm_nonneg (w-1)]
  exact avoids_slit hj hw ((mul_le_mul hc hu (norm_nonneg _) ((norm_nonneg _).trans hc)).trans he)

end LeanLibrary.CriticalChartBox
