module

public import LeanLibrary.ComplexDynamics.CriticalUnion.Match

/-! CriticalUnion — Motion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalUnion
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

def Motion (f : ℂ → ℂ) (V : Set ℂ) (k : ℤ) (x y : ℂ) :=
  (∃ n : ℕ, k = (n:ℤ) ∧ Travel f V n x y) ∨ (∃ n : ℕ, -k = (n:ℤ) ∧ Travel f V n y x)

theorem shift_motion (b : Shift h a k x y) (hi : Input h a) (hb : CriticalInverse.Based h V)
    (hx : x ≠ 0) : Motion (twist h (turn a)) (PetalExtension.source V a) k x y := by
  rcases le_total 0 k with he|he
  · have hh := (Int.toNat_of_nonneg he).symm
    exact .inl ⟨_,hh,trip_travel hb hi (b.forward hi hh) hx⟩
  have hh := (Int.toNat_of_nonneg (neg_nonneg.mpr he)).symm
  exact .inr ⟨_,hh,trip_travel hb hi (b.symm.forward hi hh) (b.ne hb hi hx)⟩

theorem section_cut (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hz : z ∈ cover H) :
    ∃ k : ℤ, z+k ∈ band B ∧ 2 ≤ (z+k).re ∧ (z+k).re ≤ 3 ∧
      Motion (twist h (turn a)) (PetalExtension.source V a)
        (k-1) (joint h a G U H z) (U (z+k)) := by
  rcases hz with hm|hh
  · have hs : narrow z := hm
    obtain ⟨ha,hb,hc⟩ := next_cut c hs
    have hu := first c p hs
    rw [mid_value hs]
    by_cases hl : 2 ≤ (z+2).re
    · refine ⟨2,?_⟩
      rw [Int.cast_ofNat]
      exact ⟨ha,hl,hc,.inl ⟨1,rfl,hu⟩⟩
    have hv : z+3 ∈ band B := by
      change 1 ≤ (z+3).re ∧ (z+3).re ≤ B
      rw [add_re,re_ofNat] at hb hl ⊢
      constructor <;> linarith [c.room]
    have ht := travel_band c.toNormalized (within_source c.toNormalized p.based) ha hv
      (n := 1) (by push_cast;ring)
    refine ⟨3,?_⟩
    rw [Int.cast_ofNat]
    refine ⟨hv,?_,?_,.inl ⟨1+1,rfl,CylinderGerm.travel_add hu ht⟩⟩ <;>
      rw [add_re,re_ofNat] at hb hl ⊢ <;> linarith
  obtain ⟨k,hl,hu⟩ := ConicalChart.cut z
  have he : z+k ∈ LocalShift.entry H := by
    refine ⟨by linarith,by linarith,?_⟩
    rw [add_im,intCast_im,add_zero]
    change H+32*(|z.re|+7) < |z.im| at hh
    linarith [abs_nonneg z.re]
  refine ⟨k,d.strip.inside he,hl,hu.le,?_⟩
  rw [high_value d c p hh]
  exact shift_motion (d.overlap_shift (high_cone hh) he (by push_cast;ring))
    d.strip.input p.based (d.nonzero p.based (high_cone hh))

end LeanLibrary.CriticalUnion
