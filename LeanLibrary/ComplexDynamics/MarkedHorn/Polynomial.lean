module

public import LeanLibrary.ComplexDynamics.MarkedHorn.Compare

/-! Pre-petals via the marked penultimate value (Kapiamba, 3.10, 4.1 and 4.14). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedHorn
open LeanLibrary.HornAssembly
open LeanLibrary.HornExterior
open LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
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

variable {m₀ : ℕ → ℕ} {E₀ : ℂ → ℂ} {A₀ : ℝ} {S₁ : ℕ → Set ℂ} {E₁ : ℕ → ℂ → ℂ}

open LeanLibrary.PrepetalShift

/-- On the cone the ordinary branch reaches the joint chart in one step. -/
theorem first (d : Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hz : z ∈ CriticalUnion.high H) :
    twist h (turn a) (sheet h a U H z) = joint h a G U H z := by
  have hh : z ∈ cone H := by
    change H+32*(|z.re|+7) < |z.im| at hz
    change H+32*(|z.re|+4) < |z.im|
    linarith
  rw [high_value d c p hz]
  simpa only [iterate_one] using ((d.translate hh (high_cone hz) (k := 1) (by simp)).forward
    d.strip.input (m := 1) (by simp)).last

/-- A uniform incoming estimate for the *unshifted* branch, with no
restriction on the sign of the imaginary coordinate. -/
theorem small_input (d : Room h a U B H)
    (he : 0 < ε) (hp : 120*‖a‖ ≤ ε)
    (hz : z ∈ CriticalUnion.high (H + margin ε)) :
    ‖sheet h a U H z‖ < ε := by
  have hu : closedBall z (16/ε^2+1) ⊆ cone H := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    have ha := abs_le.mp ((abs_re_le_norm _).trans hw)
    have hb := abs_le.mp ((abs_im_le_norm _).trans hw)
    simp only [sub_re,sub_im] at ha hb
    have hr : |w.re| ≤ |z.re|+(16/ε^2+1) := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self z.re,neg_le_abs z.re]
    have hi : |z.im| ≤ |w.im|+(16/ε^2+1) := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self w.im,neg_le_abs w.im]
    change H+33*(16/ε^2+1)+32*(|z.re|+7) < |z.im| at hz
    change H+32*(|w.re|+4) < |w.im|
    linarith
  exact small_of_step d.strip.input (d.small (hu (mem_closedBall_self (by positivity))))
    he hp (step_bound d (by positivity) hu)

def partner (a : ℂ) (U : ℂ → ℂ) (H : ℝ) :=
  other a ∘ sheet Qzero a U H

theorem polynomial (d : Room Qzero a U B H) (c : MarkedCut.Clear Qzero a B U)
    (p : CriticalInverse.Principal Qzero V G) :
    Solves (twist Qzero (turn a)) (joint Qzero a G U H) univ
      (CriticalUnion.high H) (partner a U H) := by
  refine ⟨fun z hz => ?_,mapsTo_univ _ _,fun z hz => ?_⟩
  · have hh : z ∈ cone H := by
      change H+32*(|z.re|+7) < |z.im| at hz
      change H+32*(|z.re|+4) < |z.im|
      linarith
    have ha : AnalyticAt ℂ (other a) (sheet Qzero a U H z) :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
        analyticAt_const (Complex.exp_ne_zero _)
    exact ha.comp (d.regular z hh)
  exact (alternate _ _).trans (first d c p hz)

theorem input_boundary (hd : ∀ᶠ i in atTop, Room (F₀ i) (a₀ i) (U₀ i) (M i) H)
    (ha : Tendsto a₀ atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, ∀ z ∈ S₁ i, |z.re| ≤ A₀ + |z.im|/64) :
    Boundary S₁ (fun i => sheet (F₀ i) (a₀ i) (U₀ i) H) 0 := by
  intro ε he
  have he' : Tendsto (fun i => 120*‖a₀ i‖) atTop (𝓝 0) := by
    simpa using ha.norm.const_mul 120
  refine ⟨cap H A₀ ε + 1,?_⟩
  filter_upwards [hd,hn,he'.eventually (ge_mem_nhds he)] with i hi hn' hp z hz hh
  rw [mem_ball,dist_zero_right]
  apply small_input hi he hp
  change H+margin ε+32*(|z.re|+7) < |z.im|
  unfold cap at hh
  linarith [hn' z hz]

theorem other_joint (ha : Tendsto a₀ atTop (𝓝 0)) :
    Joint (fun i => other (a₀ i)) 0 (-16/27) := by
  have h : Tendsto (fun p : ℕ × ℂ => turn (a₀ p.1)) (AnalyticMotion.along 0) (𝓝 1) := by
    simpa [turn] using ((ha.comp (AnalyticMotion.index_limit (x := 0))).const_mul kappa).cexp
  have he := ((h.mul AnalyticMotion.point_limit).const_sub (-16/27)).div h one_ne_zero
  rw [mul_zero,sub_zero,div_one] at he
  exact he

theorem polynomial_boundary
    (hd : ∀ᶠ i in atTop, Room Qzero (a₀ i) (U₀ i) (M i) H)
    (ha : Tendsto a₀ atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, ∀ z ∈ S₁ i, |z.re| ≤ A₀ + |z.im|/64) :
    Boundary S₁ (fun i => partner (a₀ i) (U₀ i) H) (-16/27) :=
  (input_boundary (F₀ := fun _ => Qzero) hd ha hn).comp (other_joint ha)

end LeanLibrary.MarkedHorn
