module

public import LeanLibrary.ComplexDynamics.PrepetalCone.Result

/-! Two-point control of the unwrapped logarithm in a passage. -/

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

theorem compare (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hx : x ∈ wide N) (hy : y ∈ wide N) :
    ‖(extended h a W N x - extended h a W N y) - (x-y)‖ ≤
      ((index N x:ℝ)+index N y)/4 + ρ*(4+|x.im-y.im|) := by
  let m := index N x
  let n := index N y
  let z := x-m
  let w := y-n
  have hz : z ∈ AbelSeam.strip := slice_strip (index_in hx)
  have hw : w ∈ AbelSeam.strip := slice_strip (index_in hy)
  have hx' : ‖extended h a W N x - W z - m‖ ≤ (m:ℝ)/4 :=
    LiftPassage.displacement (p.chain hz (limit_index hn (index_le _ _))).1
  have hy' : ‖extended h a W N y - W w - n‖ ≤ (n:ℝ)/4 :=
    LiftPassage.displacement (p.chain hw (limit_index hn (index_le _ _))).1
  have ht : ‖z-w‖ ≤ 4+|x.im-y.im| := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have he : (z-w).im = x.im-y.im := by simp [z,w]
    rw [he,sub_re]
    linarith [abs_sub z.re w.re,re_strip hz,re_strip hw]
  have hc := (p.control.start.chart.chord _ hz _ hw).trans (mul_le_mul_of_nonneg_left ht hp)
  have he : (extended h a W N x - extended h a W N y) - (x-y) =
      (extended h a W N x - W z - m) - (extended h a W N y - W w - n) +
        ((W z - W w) - (z-w)) := by unfold z w;ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hc)
  apply (norm_sub_le _ _).trans
  change _ ≤ ((m:ℝ)+n)/4
  linarith

theorem transverse_pair (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hx : x ∈ wide N) (hy : y ∈ wide N) :
    let v := extended h a W N x - extended h a W N y
    |v.re| ≤ 2*a⁻¹.re + 2*ρ*|v.im| := by
  let v := extended h a W N x - extended h a W N y
  let E := ‖v - (x-y)‖
  have h₁ : E ≤ (N:ℝ)/2 + ρ*(4+|x.im-y.im|) := by
    refine (compare p hp hn hx hy).trans ?_
    linarith [Nat.cast_le (α := ℝ) |>.mpr (index_le N x),Nat.cast_le (α := ℝ) |>.mpr (index_le N y)]
  have he : |x.im-y.im| ≤ |v.im|+E := by
    have hh := abs_im_le_norm (v-(x-y))
    rw [sub_im,sub_im x y] at hh
    have hh' := abs_sub v.im (v.im-(x.im-y.im))
    rw [sub_sub_cancel] at hh'
    exact hh'.trans (by gcongr)
  have hl : |v.re| ≤ (N:ℝ)+4+E := by
    have hh := abs_re_le_norm (v-(x-y))
    rw [sub_re,sub_re x y] at hh
    have ha := abs_le.mp (re_strip (slice_strip (index_in hx)))
    have hb := abs_le.mp (re_strip (slice_strip (index_in hy)))
    simp only [sub_re,natCast_re] at ha hb
    have hj : (index N x : ℝ) ≤ N := by exact_mod_cast index_le N x
    have hk : (index N y : ℝ) ≤ N := by exact_mod_cast index_le N y
    change _ ≤ E at hh
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
      Nat.cast_nonneg (α := ℝ) (index N x),Nat.cast_nonneg (α := ℝ) (index N y)]
  have hr := p.control.start.slope
  change |v.re| ≤ _
  linarith [mul_le_mul_of_nonneg_left he hp,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ E from norm_nonneg _),p.range.real,
    reserve_pos R D,mul_nonneg hp (abs_nonneg v.im)]

end LeanLibrary.PassageChord
