module

public import LeanLibrary.ComplexDynamics.LogarithmicCover.Select

/-! LogarithmicCover — Locate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LogarithmicCover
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

structure Located (s : ℂ) (P R H : ℝ) (Z : ℂ → ℂ) : Prop where
  width : R ≤ P
  large : 3 ≤ R
  in_cover : MapsTo Z (band P) (cover H)
  central : ∀ z ∈ box R R, narrow (Z z)
  anchor : 0 < (Z (witness s + 1)).re

theorem locate {A : ℝ} (b : Selection A H R ε) (q : Lift s (band P) Y Z)
    (hc : Decay Y P ε) (ht : ∀ z ∈ band P, |(Z z).re| ≤ A + 4*(1/256)*|(Z z).im|)
    (hP : R ≤ P) (hy : AnalyticOnNhd ℂ Y (band P)) (h1 : Y 1 = criticalValue)
    (hs : ∀ z ∈ box R R, clean Y z) (hp : s.re * (Y (witness s + 1)).im < 0) :
    Located s P R H Z := by
  have hr : 2 ≤ R := by linarith [b.size]
  have hw := box_band (H := R) hP
  have hl := principal_lift q.sign (hy.mono hw) hs h1
  have he := ChildLift.unique (show Lift s (box R R) Y Z from
    ⟨q.sign,q.cont.mono hw,fun _ hz => q.projects _ (hw hz),q.mark⟩) hl
    (convex_box _ _).isPreconnected (mark_in hr b.size)
  have hn (z : ℂ) (hz : z ∈ box R R) : narrow (Z z) := by
    rw [he hz];exact narrow_log q.sign _ _
  refine ⟨hP,b.size,covered b q hc ht hn,hn,?_⟩
  rw [he (after (box_witness q.sign hr b.size).1)]
  exact positive_log q.sign hp

theorem calibrated_decay (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s) :
    Decay (T h V a s) (a⁻¹.re-C+1) ε := by
  obtain ⟨_,_,_,hp⟩ := e.data _ _ hb _ ha hn hr _ hs
  exact decay (e.label _ hb.base).toReference hp.error

theorem signed_decay (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector a) (hs : Sign s) :
    Decay (surface T h V a s) (|a⁻¹.re|-C+1) ε := by
  unfold surface
  split_ifs with hp
  · have hu : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [abs_of_nonneg hu]
    exact calibrated_decay e hb ha hf.1 (by simpa [abs_of_pos hp] using hf.2) hs
  have ha' : angleMirror a ∈ ball (0:ℂ) δ := by simpa [angleMirror] using ha
  have hn : angleMirror a ≠ 0 := by simp [angleMirror,hf.1]
  have hr : |(angleMirror a).im| ≤ (angleMirror a).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  have hu : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [abs_of_nonpos hu,← mirror_reciprocal]
  exact (calibrated_decay e (mirror_based hb) ha' hn hr hs).mirror

end LeanLibrary.LogarithmicCover
