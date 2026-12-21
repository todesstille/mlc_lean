module

public import LeanLibrary.ComplexDynamics.PassageChord.Chart

/-! PassageChord — Level. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageChord
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
open LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

def rise (x : ℂ) := max (2*Real.pi*x.im) 0
def run (x : ℂ) := if 0 ≤ x.im then x.re else 0

theorem level (hx : x ∈ cutRegion) :
    |rise x - max (PassageLog.branch x).re 0| ≤ 1 := by
  let a := 2*Real.pi*x.im
  let b := (PassageLog.branch x).re
  have he : ‖Complex.exp (-kappa*x)‖ = Real.exp a := by
    rw [Complex.norm_exp]
    simp [a,kappa]
  have hi : Real.exp b = ‖1-Complex.exp (-kappa*x)‖ := by
    unfold b
    rw [← Complex.norm_exp,branch_exp hx,den]
  have ht := norm_sub_le (1:ℂ) (Complex.exp (-kappa*x))
  rw [norm_one,he,← hi] at ht
  have hl := norm_sub_le (1:ℂ) (1-Complex.exp (-kappa*x))
  rw [sub_sub_cancel,norm_one,he,← hi] at hl
  have hb (s t : ℝ) (h : Real.exp s ≤ 1+Real.exp t) : max s 0 ≤ max t 0 + 1 := by
    refine max_le (Real.exp_le_exp.mp ?_) (by linarith [le_max_right t 0])
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr (le_max_left t 0),
      Real.one_le_exp_iff.mpr (le_max_right t 0)]
  change |max a 0 - max b 0| ≤ 1
  rw [abs_le]
  constructor <;> linarith [hb a b hl,hb b a ht]

theorem levels (hx : x ∈ cutRegion) (hy : y ∈ cutRegion) :
    |rise x - rise y| ≤ |(PassageLog.branch x).re-(PassageLog.branch y).re|+2 := by
  have hm (r s : ℝ) : max r 0 ≤ max s 0 + |r-s| :=
    max_le (by linarith [le_abs_self (r-s),le_max_left s 0])
      (by linarith [le_max_right s 0,abs_nonneg (r-s)])
  have he := hm (PassageLog.branch y).re (PassageLog.branch x).re
  rw [abs_sub_comm] at he
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (level hx)).1,(abs_le.mp (level hx)).2,
    (abs_le.mp (level hy)).1,(abs_le.mp (level hy)).2,
    hm (PassageLog.branch x).re (PassageLog.branch y).re]

theorem phase_cost (x : ℂ) :
    |(PassageLog.branch x).im + 2*Real.pi*run x| ≤ 2*Real.pi := by
  unfold PassageLog.branch run
  split_ifs
  · rw [upperLog,add_im,phase_im,Complex.log_im,abs_le]
    constructor <;> linarith [(abs_le.mp (Complex.abs_arg_le_pi (gap x))).1,
      (abs_le.mp (Complex.abs_arg_le_pi (gap x))).2,Real.pi_pos]
  rw [lowerLog,Complex.log_im,mul_zero,add_zero]
  linarith [Complex.abs_arg_le_pi (den x),Real.pi_pos]

end LeanLibrary.PassageChord
