module

public import LeanLibrary.ComplexDynamics.PanelCalibration.Axis

/-! PanelCalibration — Ratio. -/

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

def puncturedLocal : Set ℂ := localDisk \ {0}

theorem connected : IsPreconnected puncturedLocal :=
  NoIsolatedTips.punctured_disk_connected NoIsolatedTips.polar_disk

def ratio (φ : ℂ → ℂ) (b x : ℂ) :=
  turn (-b) * slopeMap (restriction φ) (turn (-b)*x)

theorem product (hφ : ParabolicReturn.Normalized φ) (b x : ℂ) :
    x * ratio φ b x = twist (restriction φ) (turn (-b)) x := by
  rw [ratio,← mul_assoc,mul_comm x,slope_product (base_data (Or.inr hφ.class_mem)),twist]

theorem local_input (hb : turn (-b) ∈ FixedPointSplitting.window) (hx : x ∈ localDisk) :
    ‖turn (-b)*x‖ ≤ QuantitativeInverse.radius ∧ turn (-b)*x ∈ ball (0:ℂ) (1/2) := by
  have ht := (window_bounds hb).2.2.1
  have hh : ‖x‖ < QuantitativeInverse.radius/4 := mem_ball_zero_iff.mp hx
  have h₀ : ‖turn (-b)*x‖ ≤ QuantitativeInverse.radius := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg x)).trans (by linarith [norm_nonneg x])
  exact ⟨h₀,mem_ball_zero_iff.mpr (h₀.trans_lt (by norm_num [QuantitativeInverse.radius]))⟩

theorem locally_active (hφ : ParabolicReturn.Normalized φ)
    (hb : turn (-b) ∈ FixedPointSplitting.window) :
    puncturedLocal ⊆ active b φ := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hφ.based.contains (local_input hb hx.1).2
  exact ⟨⟨y,domain_sub hy,he⟩,hx.2⟩

theorem pos_ratio (hφ : ParabolicReturn.Normalized φ)
    (hb : turn (-b) ∈ FixedPointSplitting.window) (hx : x ∈ localDisk) :
    0 < (ratio φ b x).re := by
  obtain ⟨hz,_⟩ := local_input hb hx
  have hs := (ParabolicInfinity.slope_close (Or.inr hφ.class_mem) hz).1
  have hh : ‖ratio φ b x - 1‖ < 1 := by
    have hu := (window_bounds hb).2.2
    have he : ratio φ b x - 1 = turn (-b) * (slopeMap (restriction φ) (turn (-b)*x)-1) +
        (turn (-b)-1) := by unfold ratio;ring
    rw [he]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul]
    have hm := mul_le_mul_of_nonneg_right hu.1
      (norm_nonneg (slopeMap (restriction φ) (turn (-b)*x)-1))
    have ht := hu.2
    unfold QuantitativeInverse.radius at ht hz
    linarith
  have hh' := (abs_re_le_norm _).trans_lt hh
  rw [sub_re,one_re] at hh'
  linarith [(abs_lt.mp hh').1]

theorem ratio_log (hφ : ParabolicReturn.Normalized φ)
    (hb : turn (-b) ∈ FixedPointSplitting.window) (hx : x ∈ localDisk) :
    AnalyticAt ℂ (fun y => Complex.log (ratio φ b y)) x := by
  have hf := (slope_analytic (base_data (Or.inr hφ.class_mem))).1 _ (local_input hb hx).2
  have hg : AnalyticAt ℂ (ratio φ b) x := analyticAt_const.mul
    (hf.comp (f := fun z => turn (-b)*z) (analyticAt_const.mul analyticAt_id))
  exact hg.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (pos_ratio hφ hb hx)))

end LeanLibrary.PanelCalibration
