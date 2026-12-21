module

public import LeanLibrary.ComplexDynamics.PrepetalCore.Result

/-! The logarithmic argument on the outer part of the pre-petal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCone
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

variable {A₀ : ℝ}

/-- The sign s selects the end at which the exponential shrinks. -/
def face (s : ℂ) (H : ℝ) :=
  {z : ℂ | H + 32*(|z.re|+7) < s.re*z.im}

theorem face_open (s : ℂ) (H : ℝ) : IsOpen (face s H) :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem face_high (hs : Sign s) (hz : z ∈ face s H) : z ∈ CriticalUnion.high H := by
  change H+32*(|z.re|+7) < s.re*z.im at hz
  change H+32*(|z.re|+7) < |z.im|
  refine lt_of_lt_of_le hz ?_
  rcases hs with rfl|rfl <;> simp only [one_re,neg_re,one_mul,neg_mul]
  · exact le_abs_self _
  exact neg_le_abs _

theorem floor_mono (A₀ : ℝ) {H K : ℝ} (h : H ≤ K) :
    floorSize A₀ K ≤ floorSize A₀ H := by
  unfold floorSize
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem relax (b : Selection A₀ H R ε) (h : K ≤ H) : Selection A₀ K R ε := by
  have he := floor_mono A₀ h
  refine ⟨b.size,b.positive,b.small,b.accuracy,by linarith [b.low],?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num) (LogarithmicCover.positive _ _) he).trans b.reach

theorem low (q : Lift s (band P) Y Z) (hz : z ∈ band P)
    (ht : |(Z z).re| ≤ A₀ + 4*(1/256)*|(Z z).im|) (hH : 0 ≤ H+32*(A₀+7))
    (hh : Z z ∉ face s H) : floorSize A₀ H ≤ ‖Y z‖ := by
  by_cases hp : s.re * (Z z).im ≤ 0
  · rw [← q.projects z hz]
    change floorSize A₀ H ≤ ‖criticalValue * Complex.exp (ChildLift.factor s * Z z)‖
    rw [norm_mul,Complex.norm_exp]
    have he : (ChildLift.factor s * Z z).re = -(2*Real.pi)*(s.re * (Z z).im) := by
      rcases q.sign with rfl|rfl <;> simp [ChildLift.factor,kappa,mul_re,mul_im]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [he,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  apply low_bound q hz ht
  have he : s.re * (Z z).im = |(Z z).im| := by
    rcases q.sign with rfl|rfl <;> simp only [one_re,neg_re,one_mul,neg_mul] at hp ⊢
    · exact (abs_of_pos (not_le.mp hp)).symm
    exact (abs_of_neg (by linarith)).symm
  exact fun h => hh (by change H+32*(|(Z z).re|+7) < s.re * (Z z).im;rw [he];exact h)

theorem outside (b : Selection A₀ H R ε) (q : Lift s (band P) Y Z) (hc : Decay Y P ε)
    (ht : ∀ z ∈ band P, |(Z z).re| ≤ A₀ + 4*(1/256)*|(Z z).im|)
    (hH : 0 ≤ H+32*(A₀+7)) (hz : z ∈ endSet R (P-1)) :
    Z (PrepetalCore.next z) ∈ face s H := by
  have hx : z+1 ∈ band P := by
    refine ⟨shift_target hz.1.1,?_⟩
    rw [add_re,one_re];linarith [hz.1.2]
  by_contra hn
  have hu := low q hx (ht _ hx) hH hn
  have hv := mul_le_mul_of_nonneg_right
    (show floorSize A₀ H/2 ≤ ‖Y (z+1)‖-ε by linarith [b.low]) (by positivity : 0 ≤ 1+‖z+1‖)
  have he : ‖z+1‖ < 6/floorSize A₀ H := by
    rw [lt_div_iff₀ (LogarithmicCover.positive A₀ H)]
    linarith [hc _ hx,LogarithmicCover.positive A₀ H]
  have hl : scale z ≤ ‖z+1‖ := by
    apply max_le
    · have h := re_le_norm (z+1)
      rw [add_re,one_re] at h;linarith
    simpa using abs_im_le_norm (z+1)
  exact (he.trans_le b.reach).not_ge (le_trans hz.2 hl)

end LeanLibrary.PrepetalCone
