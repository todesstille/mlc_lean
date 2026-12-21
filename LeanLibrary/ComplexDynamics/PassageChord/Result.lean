module

public import LeanLibrary.ComplexDynamics.PassageChord.Level

/-! PassageChord — Result. -/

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

theorem real_cost (hx : |x.re| ≤ 3+4*ρ*|x.im|) (hy : |y.re| ≤ 3+4*ρ*|y.im|)
    (hxy : |x.re-y.re| ≤ 3+4*ρ*|x.im-y.im|) :
    |2*Real.pi*(run x-run y)| ≤ 6*Real.pi+4*ρ*|rise x-rise y| := by
  have hp : 0 < 2*Real.pi := by positivity
  have aux {a b : ℝ} (h : |a| ≤ 3+4*ρ*|b|) :
      |2*Real.pi*a| ≤ 6*Real.pi+4*ρ*|2*Real.pi*b| := by
    rw [abs_mul _ a,abs_mul _ b,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left h hp.le]
  unfold run rise
  by_cases ex : 0 ≤ x.im
  · rw [ite_eq_left ex,max_eq_left (mul_nonneg hp.le ex)]
    by_cases ey : 0 ≤ y.im
    · rw [ite_eq_left ey,max_eq_left (mul_nonneg hp.le ey),← mul_sub]
      exact aux hxy
    rw [ite_eq_right ey,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge ey)),
      sub_zero,sub_zero]
    exact aux hx
  rw [ite_eq_right ex,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge ex))]
  by_cases ey : 0 ≤ y.im
  · rw [ite_eq_left ey,max_eq_left (mul_nonneg hp.le ey),zero_sub,zero_sub,mul_neg,abs_neg,abs_neg]
    exact aux hy
  rw [ite_eq_right ey,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge ey)),
    sub_self,mul_zero,abs_zero,mul_zero,add_zero]
  positivity

theorem chord (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (ht : |a⁻¹.im| ≤ ρ*a⁻¹.re) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hz : z ∈ wide N) (hw : w ∈ wide N) :
    let v := PassageLog.coord h a W N z - PassageLog.coord h a W N w
    |v.im| ≤ 10*Real.pi + 4*ρ*(2+|v.re|) := by
  let x := a * extended h a W N z
  let y := a * extended h a W N w
  have he := scale_transverse p.range hp p.control.start.slope ht (transverse_pair p hp hn hz hw)
  rw [mul_sub,sub_re,sub_im] at he
  have hc := real_cost (scaled_slope p hp ht hn hz) (scaled_slope p hp ht hn hw) he
  have hd := mul_le_mul_of_nonneg_left (levels (passage_cut p hn hz) (passage_cut p hn hw))
    (show 0 ≤ 4*ρ by positivity)
  have hl := abs_le.mp (phase_cost x)
  have hr := abs_le.mp (phase_cost y)
  dsimp only [PassageLog.coord,sub_re,sub_im]
  unfold x at hl
  unfold y at hr
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,(abs_le.mp hc).1,(abs_le.mp hc).2,hd]

end LeanLibrary.PassageChord
