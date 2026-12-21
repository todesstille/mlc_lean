module

public import LeanLibrary.ComplexDynamics.CompactReentry.Wide

/-! Re-entry for every moving compact configuration with a parabolic clock margin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactReentry

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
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
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

/-- The window and the center may depend on the sequence index. -/
def Prepared (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B r : ℝ) :=
  ∃ (D R ρ ε : ℝ) (W Z : ℂ → ℂ) (N m : ℕ) (t : ℂ),
    Passage h a D R ρ W ∧ (N:ℝ)+reserve R D ≤ a⁻¹.re ∧ theta a D ⊆ liftDomain h a ∧
    Transport h Z a t (projected h a W N) U N m B ε ∧ Space a t B R r N m

def Located (f : ℂ → ℂ) (n : ℕ) (α : ℕ → ℂ) (U : ℕ → ℂ → ℂ) (B : ℕ → ℝ) :=
  ∀ x, CompactDiagram.deep f n x →
    ∀ᶠ p in along x, p.2 ∈ U p.1 '' located (α p.1) (B p.1) (n/10)

theorem located_reentry {C : ℕ → ℂ → ℂ} {B : ℕ → ℝ}
    (hf : f ∈ baseClass) (ha : Tendsto α atTop (𝓝 0))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0)
    (hu : ∀ᶠ l in atTop, Prepared (g l) (α l) (C l) (B l) (n/10)) :
    Located f n α C B := by
  have hi : ∀ᶠ l in atTop, Input (g l) (α l) := by
    filter_upwards [hu] with l hl
    obtain ⟨_,_,_,_,_,_,_,_,_,p,_⟩ := hl
    exact p.control.input
  intro x hx
  have hn : x ≠ 0 := by
    intro he
    have hh := hx.1
    rw [he,mul_zero,inv_zero,zero_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hl,he⟩ := sheet_limit hf ha hi hm hn
  have hr := continuous_re.continuousAt.tendsto.comp (show Tendsto _ _ _ from hl)
  have hc := (show Tendsto _ _ _ from hl).norm
  have hd : (-(coeff f * x)⁻¹).re < -(3*((n:ℝ)/10)) := by
    rw [neg_re]
    linarith [hx.1,Nat.cast_nonneg (α := ℝ) n]
  have hb : ‖-(coeff f*x)⁻¹‖ < 50*((n:ℝ)/10) := by rw [norm_neg];linarith [hx.2]
  filter_upwards [index_limit.eventually hu,he,hr.eventually (gt_mem_nhds hd),
    hc.eventually (gt_mem_nhds hb)] with q hq h₁ h₂ h₃
  obtain ⟨_,_,_,_,_,_,_,_,_,p,hp,hv,d,hs⟩ := hq
  rw [← h₁]
  exact cover_bound p hp hv d hs (by exact lt_neg.mpr h₂) h₃

theorem reentry {C : ℕ → ℂ → ℂ} {B : ℕ → ℝ}
    (hf : f ∈ baseClass) (ha : Tendsto α atTop (𝓝 0))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0)
    (hu : ∀ᶠ l in atTop, Prepared (g l) (α l) (C l) (B l) (n/10)) :
    Reentry f n C B := by
  intro x hx
  filter_upwards [located_reentry hf ha hm hu x hx] with p hp using image_mono inter_subset_left hp

end LeanLibrary.CompactReentry
