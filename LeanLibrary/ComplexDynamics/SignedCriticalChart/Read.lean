module

public import LeanLibrary.ComplexDynamics.SignedCriticalChart.Reflect

/-! SignedCriticalChart — Read. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedCriticalChart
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

structure Link (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (m : ℕ) (R H B : ℝ)
    (U Y F : ℂ → ℂ) : Prop where
  branch : CriticalChartBox.Realized h V a m R H F
  reads : ∀ z ∈ box R H, ∃ w ∈ band B, project a s w = Y z ∧
    Travel (twist h (turn a)) (PetalExtension.source V a) 1 (F z) (U w)

theorem Link.exterior {D₀ : Set ℂ} {P₀ : Prop}
    (lk : Link h V a s m R H (|a⁻¹.re|-C+1) (surface T h V a s) Y Z)
    (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hw : turn a ∈ FixedPointSplitting.window)
    (ht : sector a) (hs : Sign s) (hμ : 2 < μ)
    (hx : Exterior (twist h (turn a)) (PetalExtension.source V a) D₀ P₀)
    (hz : z ∈ box R H) : Y z ∈ output T h V a s D₀ ↔ Z z ∈ D₀ := by
  obtain ⟨w,hw',he,hf⟩ := lk.reads z hz
  have hh := (ExteriorCylinder.descend e.pick hb ha hw ht hs hμ hx).2 w hw'
  rw [he,← hf.endpoint] at hh
  exact hh.trans (hx.inv.orbit (fun j hj => (hf.path j hj.le).1))

theorem right_reads (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h V G)
    (hs : Sign s) (ha : 0 < a.re) (hn : Y z ≠ 0) :
    ∃ w ∈ band B, project a s w = Y z ∧
      Travel (twist h (turn a)) (PetalExtension.source V a) 1
        (CriticalChartStep.chart a s G U Y z) (U w) := by
  have ht := narrow_log hs Y z
  refine ⟨_,(next_cut c ht).1,?_,CriticalChartStep.first c p ht⟩
  rw [project,ite_eq_left ha]
  have he := shifted_point hs (logarithm s Y z) 2
  norm_num only [Nat.cast_ofNat] at he
  change liftPoint s (logarithm s Y z + 2) = _
  rw [he]
  have hv : criticalValue ≠ 0 := by norm_num [criticalValue]
  change criticalValue * Complex.exp (ChildLift.factor s *
    (Complex.log (Y z / criticalValue) / ChildLift.factor s)) = _
  rw [mul_div_cancel₀ _ (ChildLift.nonzero hs),Complex.exp_log (div_ne_zero hn hv),
    mul_div_cancel₀ _ hv]

theorem surface_nonzero (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (hv : v ∈ ball (0:ℂ) δ) (ht : sector v) (hi : Sign i) (hw : R ≤ μ+1)
    (hz : z ∈ box R H) : surface T h V v i z ≠ 0 := by
  unfold surface
  split_ifs with hpos
  · obtain ⟨_,hm,hc⟩ := e.base hb hv ht.1 (by simpa [abs_of_pos hpos] using ht.2) hi
    exact (hc.avoids (box_band (by linarith : R ≤ v⁻¹.re-C+1) hz)).1
  have hu : angleMirror v ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hv
  obtain ⟨_,hm,hc⟩ := e.base (mirror_based hb) hu
    (by simp [angleMirror,ht.1]) (by simpa [angleMirror,abs_of_nonpos (not_lt.mp hpos)] using ht.2) hi
  have hn := (hc.avoids (box_band (by linarith : R ≤ (angleMirror v)⁻¹.re-C+1) (conj_box hz))).1
  simpa only [mirror,opposite,map_ne_zero_iff _ (starRingEnd ℂ).injective] using hn

end LeanLibrary.SignedCriticalChart
