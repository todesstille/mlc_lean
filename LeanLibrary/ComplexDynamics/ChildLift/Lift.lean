module

public import LeanLibrary.ComplexDynamics.PanelCalibration.Result

/-! The normalized logarithmic child lift on a whole band. -/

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

theorem log_convex (ha : Convex ℝ A) (hx : x ∈ A)
    (hc : ContinuousOn Y A) (hn : ∀ z ∈ A, Y z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L A ∧ ∀ z ∈ A, Complex.exp (L z) = Y z := by
  let G : unitInterval × A → ℂ := fun p => AffineMap.lineMap x (p.2:ℂ) (p.1:ℝ)
  have hg (p : unitInterval × A) : G p ∈ A := ha.lineMap_mem hx p.2.property p.1.property
  have ht : Continuous G := by
    simp only [G,AffineMap.lineMap_apply]
    fun_prop
  let H : C(unitInterval × A, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨Y (G p),hn _ (hg p)⟩,(hc.comp_continuous ht hg).subtype_mk _⟩
  let f : C(A,ℂ) := ⟨fun _ => Complex.log (Y x),continuous_const⟩
  have he (z : A) : H (0,z) = ⟨Complex.exp (f z),Complex.exp_ne_zero _⟩ := by
    apply Subtype.ext
    change Y (G (0,z)) = Complex.exp (Complex.log (Y x))
    simp [G,Complex.exp_log (hn _ hx)]
  let L := Complex.isCoveringMap_exp.liftHomotopy H f he
  classical
  refine ⟨fun z => if h : z ∈ A then L (1,⟨z,h⟩) else 0,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : A.domRestrict (fun z => if h : z ∈ A then L (1,⟨z,h⟩) else 0) =
        fun z : A => L (1,z) := by ext z;simp [Set.domRestrict]
    rw [heq]
    exact L.continuous.comp (continuous_const.prodMk continuous_id)
  intro z hz
  simp only [dite_eq_left hz]
  have hl : Complex.exp (L (1,⟨z,hz⟩)) = Y (G (1,⟨z,hz⟩)) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f he) _)
  simpa [G] using hl

structure Lift (s : ℂ) (A : Set ℂ) (Y Z : ℂ → ℂ) : Prop where
  sign : Sign s
  cont : ContinuousOn Z A
  projects : ∀ z ∈ A, liftPoint s (Z z) = Y z
  mark : Z 1 = 0

def factor (s : ℂ) := -kappa * -s

theorem nonzero (hs : Sign s) : factor s ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2)
    (neg_ne_zero.mpr (by rcases hs with rfl|rfl <;> norm_num))

theorem lifted (hs : Sign s) (ha : Convex ℝ A) (h1 : (1:ℂ) ∈ A)
    (hc : ContinuousOn Y A) (hn : ∀ z ∈ A, Y z ≠ 0) (hy : Y 1 = criticalValue) :
    ∃ Z, Lift s A Y Z := by
  obtain ⟨L,hL,he⟩ := log_convex ha h1 hc hn
  refine ⟨fun z => (L z-L 1)/factor s,hs,(hL.sub continuousOn_const).div_const _,?_,by simp⟩
  intro z hz
  change criticalValue * Complex.exp (factor s * ((L z-L 1)/factor s)) = _
  rw [mul_div_cancel₀ _ (nonzero hs),Complex.exp_sub,he z hz,he 1 h1,← hy,
    mul_div_cancel₀ _ (hn _ h1)]

theorem convex_band (P : ℝ) : Convex ℝ (band P) :=
  (convex_halfSpace_re_ge 1).inter (convex_halfSpace_re_le P)

theorem normalized_lift (hs : Sign s) (u : NormalizedTransit.Normalized h a P Y) :
    ∃ Z, Lift s (band P) Y Z :=
  lifted hs (convex_band P) ⟨by simp [AttractingSector.target],by simpa using u.width⟩ u.analytic.continuousOn
    (fun _ hz => (u.avoids hz).1) u.mark

end LeanLibrary.ChildLift
