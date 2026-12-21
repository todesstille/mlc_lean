module

public import LeanLibrary.ComplexDynamics.ConicalTube.Rigid

/-! ConicalTube — Pair. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalTube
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

variable {A₀ : ℝ}

def ceilingHeight (H A₀ : ℝ) := 2*H+64*(A₀+2)
def widthNeeded (J : ℕ) (A₀ : ℝ) := 2*A₀+J+12

theorem Rigid.ordered_pair (d : Rigid h a U B H J)
    (hp : 0 ≤ A₀) (hb : widthNeeded J A₀ ≤ B)
    (hz : z ∈ CriticalUnion.high (ceilingHeight H A₀))
    (hw : w ∈ CriticalUnion.high (ceilingHeight H A₀))
    (hxy : |z.re-w.re| ≤ A₀ + |z.im-w.im|/64)
    (ht : |z.im-w.im| ≤ |z.im|)
    (he : sheet h a U H (z+1) = sheet h a U H (w+1)) : z = w := by
  have hc : H ≤ ceilingHeight H A₀ := by unfold ceilingHeight;linarith [d.high]
  have hu {u : ℂ} (h : u ∈ CriticalUnion.high (ceilingHeight H A₀)) :
      u+1 ∈ cone H := high_cone (show u ∈ CriticalUnion.high H from
    lt_of_le_of_lt (add_le_add_left hc _) h)
  obtain ⟨i,hi,hi'⟩ := ConicalChart.cut (z+1)
  obtain ⟨j,hj,hj'⟩ := ConicalChart.cut (w+1)
  have hx := in_entry (hu hz) hi hi'
  have hy := in_entry (hu hw) hj hj'
  have h₁ := d.room.overlap_shift (hu hz) hx rfl
  have h₂ := d.room.overlap_shift (hu hw) hy rfl
  rw [he] at h₁
  have hs := h₁.symm.trans h₂
  have hk : ((-i+j).natAbs:ℝ) ≤ A₀+1+|z.im-w.im|/64 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_add,Int.cast_neg,abs_le]
    simp only [add_re,one_re,intCast_re] at hi hi' hj hj'
    constructor <;> linarith [(abs_le.mp hxy).1,(abs_le.mp hxy).2]
  have hh : H+32*(-i+j).natAbs ≤ |(z+1+(i:ℂ)).im| := by
    simp only [add_im,one_im,intCast_im,add_zero]
    change ceilingHeight H A₀ + 32*(|z.re|+7) < |z.im| at hz
    unfold ceilingHeight at hz
    linarith [abs_nonneg z.re,d.high]
  have hr := d.limit hx hy hh hs
  simp only [add_im,one_im,intCast_im,add_zero] at hr
  have hm : 4+((-i+j).natAbs:ℝ) ≤ B := by
    unfold widthNeeded at hb
    linarith [Nat.cast_nonneg (α := ℝ) J]
  have he' := d.recover hx hy hs hm
  push_cast at he'
  linear_combination he'

theorem Rigid.pair (d : Rigid h a U B H J)
    (hp : 0 ≤ A₀) (hb : widthNeeded J A₀ ≤ B) (hs : Sign s)
    (hz : z ∈ face s (ceilingHeight H A₀)) (hw : w ∈ face s (ceilingHeight H A₀))
    (hxy : |z.re-w.re| ≤ A₀ + |z.im-w.im|/64)
    (he : sheet h a U H (z+1) = sheet h a U H (w+1)) : z = w := by
  have ht : |z.im-w.im| ≤ max |z.im| |w.im| := by
    have hh := d.high
    change ceilingHeight H A₀ + 32*(|z.re|+7) < s.re*z.im at hz
    change ceilingHeight H A₀ + 32*(|w.re|+7) < s.re*w.im at hw
    unfold ceilingHeight at hz hw
    rw [abs_le]
    have hu := le_max_left |z.im| |w.im|
    have hv := le_max_right |z.im| |w.im|
    rcases hs with rfl|rfl <;> simp only [neg_re,one_re] at hz hw <;>
      constructor <;> linarith [abs_nonneg z.re,abs_nonneg w.re,
        le_abs_self z.im,le_abs_self w.im,neg_le_abs z.im,neg_le_abs w.im]
  rcases le_total |w.im| |z.im| with hm|hm
  · rw [max_eq_left hm] at ht
    exact d.ordered_pair hp hb (face_high hs hz) (face_high hs hw) hxy ht he
  rw [max_eq_right hm,abs_sub_comm] at ht
  rw [abs_sub_comm,abs_sub_comm z.im] at hxy
  exact (d.ordered_pair hp hb (face_high hs hw) (face_high hs hz) hxy ht he.symm).symm

end LeanLibrary.ConicalTube
