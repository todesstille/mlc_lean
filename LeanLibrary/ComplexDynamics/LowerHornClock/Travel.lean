module

public import LeanLibrary.ComplexDynamics.UniformPhysicalBand.Result

/-! Actual logarithmic displacement on the lower horn. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornClock
open LeanLibrary.TransportWinding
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

variable {E₀ : ℂ → ℂ}

theorem in_range (hi : Input h a) (hx : x ∈ localDisk) :
    ‖turn a*x‖ ≤ QuantitativeInverse.radius ∧ turn a*x ∈ ball (0:ℂ) (1/2) := by
  simpa only [neg_neg] using local_input (b := -a) (by simpa using hi.window_mem) hx

theorem slit (hi : Input h a) (hx : x ∈ localDisk) :
    multiplierAt h (turn a) x ∈ Complex.slitPlane := by
  obtain ⟨hz,_⟩ := in_range hi hx
  have hs := (ParabolicInfinity.slope_close hi.base hz).1
  have hu := (window_bounds hi.window_mem).2.2
  have hh : ‖multiplierAt h (turn a) x - 1‖ < 1 := by
    have he : multiplierAt h (turn a) x - 1 =
        turn a * (slopeMap h (turn a*x)-1) + (turn a-1) := by unfold multiplierAt;ring
    rw [he]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul]
    have hm := mul_le_mul_of_nonneg_right hu.1 (norm_nonneg (slopeMap h (turn a*x)-1))
    have ht := hu.2
    unfold QuantitativeInverse.radius at ht hz
    linarith
  have ha := (abs_re_le_norm _).trans_lt hh
  rw [sub_re,one_re] at ha
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp ha).1]))

/-- Use a separate principal logarithm at each physical step, even for long trips. -/
def travelLog (h : ℂ → ℂ) (a : ℂ) (n : ℕ) (x : ℂ) :=
  ∑ i ∈ Finset.range n, Complex.log (multiplierAt h (turn a) ((twist h (turn a))^[i] x))

theorem regular_log (hi : Input h a) (b : Trip h a n x y) :
    AnalyticAt ℂ (travelLog h a n) x := by
  unfold travelLog
  apply Finset.analyticAt_fun_sum
  intro i hi'
  have hu := (Finset.mem_range.mp hi').le
  have hx := b.stays i hu
  have hf := (slope_analytic (base_data hi.base)).1 _ (in_range hi hx).2
  have hg : AnalyticAt ℂ (multiplierAt h (turn a)) ((twist h (turn a))^[i] x) :=
    analyticAt_const.mul (hf.comp (f := fun z => turn a*z) (analyticAt_const.mul analyticAt_id))
  exact (hg.clog (slit hi hx)).comp (f := (twist h (turn a))^[i])
    (LocalShift.regular hi (fun j hj => b.stays j (hj.trans hu)))

theorem project_log (hi : Input h a) (b : Trip h a n x y) :
    x * Complex.exp (travelLog h a n x) = y := by
  induction n generalizing y with
  | zero => simpa [travelLog] using b.last
  | succ n ih =>
    have he := ih (b.cut (show n ≤ n+1 by omega)).1
    unfold travelLog at he ⊢
    rw [Finset.sum_range_succ,Complex.exp_add,← mul_assoc,he,
      Complex.exp_log (Complex.slitPlane_ne_zero (slit hi (b.stays n (by omega)))),
      multiple hi.base,← iterate_succ_apply' (twist h (turn a)) n x,b.last]

theorem fixed_trip (hi : Input h a) (n : ℕ) :
    Trip h a n (fixedPt h a) (fixedPt h a) := by
  have he : IsFixedPt (twist h (turn a)) (fixedPt h a) := by
    have hf : fixedPt h a ∈ {z | z ∈ localDisk ∧ twist h (turn a) z = z} := by
      rw [fixed_set hi.base hi.window_mem]
      exact Or.inr rfl
    exact hf.2
  exact ⟨he.iterate n,fun i _ => (he.iterate i).symm ▸ (fixed_location hi).2⟩

theorem zero_log (hi : Input h a) (n : ℕ) :
    travelLog h a n (fixedPt h a) = 0 := by
  have he : multiplierAt h (turn a) (fixedPt h a) = 1 :=
    mul_left_cancel₀ (fixed_location hi).1
      ((multiple hi.base _ _).trans ((fixed_trip hi 1).last.trans (mul_one _).symm))
  apply Finset.sum_eq_zero
  intro i _
  rw [(fixed_trip hi i).last,he,Complex.log_one]

end LeanLibrary.LowerHornClock
