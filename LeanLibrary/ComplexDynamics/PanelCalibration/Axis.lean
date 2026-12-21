module

public import LeanLibrary.ComplexDynamics.PanelCalibration.Samples

/-! PanelCalibration — Axis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCalibration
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

theorem signed_limit (hs : Sign s) (ha : 0 < a.re)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (b : Band t r N n) :
    Tendsto (fun j : ℕ => start h a D W N n (level s j 1+t)-(level s j 1+t)+n)
      atTop (𝓝 (s * angle h a s)) := by
  have hw : 1 + t ∈ wide N := by
    simpa [level] using (b.inside (H := 0) hs (by norm_num : (1:ℝ) ∈ Set.Icc 1 2))
  rcases hs with rfl|rfl
  · have hl := upper_limit p hn win (U := fun _ => 1+t) tendsto_const_nhds hw
      (by simp;linarith [b.depth]) (d := fun j => (1:ℂ)*j*I) (by simp)
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha)
    simpa [angle,EndMultiplier.shifted] using hl
  · have hl := lower_limit p hn win (U := fun _ => 1+t) tendsto_const_nhds hw
      (by simp;linarith [b.depth]) (d := fun j => (-1:ℂ)*j*I) (by simp)
      (by simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha))
    simpa [angle,EndMultiplier.shifted,show (-1:ℂ) ≠ 1 by norm_num] using hl

def axis (s : ℂ) (E : Label → ℂ → ℂ) (j : ℕ) := projection s E .a (level s j 1)

theorem circles (hs : Sign s) :
    Tendsto (fun j : ℕ => panel s .a (level s j 1)) atTop (𝓝[≠] 0) := by
  apply tendsto_def.mpr
  intro V hV
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (circles_near hs (p := fun z => z ∈ V) hV)] with j hj
  exact hj 1 (by norm_num)

theorem on_axis (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ) :
    Tendsto (axis s E) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun j => q.atlas.nonzero .a _
    (level_cell q.sign (Nat.cast_nonneg (α := ℝ) j) (by norm_num))⟩
  have hz := (circles q.sign).mono_right nhdsWithin_le_nhds
  have hc := (g.normal.analytic 0 collar_zero).continuousAt.tendsto.comp hz
  have ht := (tendsto_const_nhds (x := turn b)).mul hc
  rw [g.normal.map_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [hz.eventually (collar_open.eventually_mem collar_zero)] with j hj
  exact (g.marked .a _ (level_cell q.sign (Nat.cast_nonneg (α := ℝ) j)
    (by norm_num : (1:ℝ) ∈ Set.Icc 1 2)) hj).symm

theorem unwrapped (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) :
    Tendsto (delay s (angle h a s) l E φ ∘ axis s E) atTop (𝓝 (s * angle h a s)) := by
  have fc := f
  obtain ⟨R,ρ,ε,K,Z,m,p,hn,_,_,_,win,b,_,_,_,_,ha,_⟩ := fc
  apply (signed_limit q.sign ha p hn win b).congr'
  have hz := (circles q.sign).mono_right nhdsWithin_le_nhds
  filter_upwards [hz.eventually (collar_open.eventually_mem collar_zero),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (H+1))] with j hj hh
  exact (sampled q g f hm ht hs (level_cell q.sign (Nat.cast_nonneg (α := ℝ) j)
    (by norm_num : (1:ℝ) ∈ Set.Icc 1 2)) hj (by rw [(parts q.sign j 1).2];exact hh)).symm

end LeanLibrary.PanelCalibration
