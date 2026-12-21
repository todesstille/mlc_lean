module

public import LeanLibrary.ComplexDynamics.CylinderGerm.Seam

/-! Analytic continuation of the actual return map across all representative seams. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderGerm

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SectorAtlas LeanLibrary.FatouStrip LeanLibrary.PetalProjection
open LeanLibrary.TransitionGerm LeanLibrary.PeriodicLift
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable {i : Label} {φ : ℂ → ℂ}
variable {p : PetalData (twist h (turn a)) V}

def region (φ : ℂ → ℂ) (b : ℂ) := {x | turn (-b) * x ∈ φ '' collar}
def renorm (φ : ℂ → ℂ) (b : ℂ) := twist (restriction φ) (turn (-b))

theorem open_region (hφ : ParabolicReturn.Normalized φ) (b : ℂ) : IsOpen (region φ b) :=
  hφ.open_image.preimage (continuous_const.mul continuous_id)

theorem analytic_region (hφ : ParabolicReturn.Normalized φ) (b : ℂ) :
    AnalyticOnNhd ℂ (renorm φ b) (region φ b) := by
  intro x hx
  exact (hφ.return_analytic _ hx).comp (f := fun z => turn (-b)*z)
    (analyticAt_const.fun_mul analyticAt_id)

theorem before_after (hp : Full h V a s U B l E) (hw : w ∈ cell s i) :
    w ∈ OrbitComparison.band B ∧ B < (E i w).re+l := by
  have hz := hp.patch.range _ _ hw
  have hb : w ∈ OrbitComparison.band B := ⟨hw.1.1,by linarith [hw.1.2,hz.1,hz.2]⟩
  refine ⟨hb,?_⟩
  by_contra! h
  have he := hp.patch.returns i w hw
  rw [PerturbedAtlas.iterate hp.normal (PerturbedAtlas.inside hz) h] at he
  have hc : E i w + l ∈ OrbitComparison.band B := ⟨nat_target (PerturbedAtlas.inside hz).1 _,
    by simpa only [add_re,natCast_re] using h⟩
  have hr := congrArg Complex.re (hp.normal.univalent hc hb he)
  rw [add_re,natCast_re] at hr
  linarith [hw.1.2,hz.1,Nat.cast_nonneg (α := ℝ) l]

theorem panel_injective (hp : Full h V a s U B l E) (i : Label) :
    InjOn (fun w => U (E i w)) (cell s i) := by
  intro v hv w hw he
  change U (E i v) = U (E i w) at he
  apply hp.normal.univalent (before_after hp hv).1 (before_after hp hw).1
  rw [← hp.patch.returns i v hv,← hp.patch.returns i w hw,he]

theorem locate (hp : Full h V a s U B l E) (hB : p.width = B-1)
    (hu : ∀ w : ℂ, 1 ≤ w.re → p.inv w = U w) (hw : w ∈ cell s i) :
    (U (E i w) ∈ p.region ∧ p.coord (U (E i w)) = E i w) ∧
    (U w ∈ p.region ∧ p.coord (U w) = w) := by
  have hz := hp.patch.range i w hw
  have aux {x : ℂ} (h₁ : 1 ≤ x.re) (h₂ : x.re < p.width) :
      U x ∈ p.region ∧ p.coord (U x) = x := by
    have hh : x ∈ FatouStrip.band p.width := ⟨by linarith,h₂⟩
    rw [← hu _ h₁]
    exact ⟨p.covers hh,p.right hh⟩
  exact ⟨aux (by linarith [hz.1]) (by linarith [hz.2]),
    aux hw.1.1 (by linarith [hz.1,hz.2,hw.1.2])⟩

theorem panel_germ (hp : Full h V a s U B l E) (hB : p.width = B-1)
    (hu : ∀ w : ℂ, 1 ≤ w.re → p.inv w = U w)
    (hφ : Rotated s b (PerturbedAtlas.projection s E) φ)
    (hw : w ∈ cell s i) (hc : panel s i w ∈ collar)
    (hx : criticalValue * cylinder s (E i w) ∈ region φ b) :
    ∀ᶠ z in 𝓝 (U (E i w)),
      renorm φ b (read p s z) = read p s ((twist h (turn a))^[l] z) := by
  obtain ⟨⟨hy,hy'⟩,hz,hz'⟩ := locate hp hB hu hw
  have he : read p s (U (E i w)) ∈ region φ b := by rwa [read,hy']
  have hf := hp.paths i w hw
  have ha := segment_analytic p.analytic (a := U (E i w)) (n := l) (fun j hj => (hf.path j hj).1)
  have hz₀ : (twist h (turn a))^[l] (U (E i w)) ∈ p.region := by rwa [hf.endpoint]
  have hY : ContinuousWithinAt (fun v => U (E i v)) (cell s i) w :=
    (hp.normal.analytic _ (PerturbedAtlas.inside (hp.patch.range i w hw))).continuousAt.comp_continuousWithinAt
      (hp.patch.continuous i w hw)
  refine image_germ (Y := fun v => U (E i v)) (L := renorm φ b ∘ read p s)
    (F := read p s ∘ (twist h (turn a))^[l]) hw hY (panel_injective hp i)
    ((analytic_region hφ.normal b _ he).comp (regular hp.sign hy).1)
    ((regular hp.sign hz₀).1.comp ha) ?_
  have hpanel : ContinuousWithinAt (panel s i) (cell s i) w :=
    (panel_continuous hp.sign i w hw.1).mono fun _ hv => hv.1
  filter_upwards [self_mem_nhdsWithin,hpanel.preimage_mem_nhdsWithin
    (collar_open.mem_nhds hc)] with v hv hcv
  obtain ⟨⟨_,h₁⟩,_,h₂⟩ := locate hp hB hu hv
  simp only [comp_apply,read,h₁,hp.patch.returns i v hv,h₂]
  exact hφ.on_panel hv hcv

end LeanLibrary.CylinderGerm
