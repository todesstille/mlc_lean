module

public import LeanLibrary.ComplexDynamics.MarkedAtlas.Active

/-! Independence of the auxiliary strip length on overlaps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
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

theorem wide_mono (hk : N ≤ m) : wide N ⊆ wide m := by
  intro z hz
  exact ⟨hz.1,by linarith [hz.2,Nat.cast_le (α := ℝ) |>.mpr hk]⟩

theorem same_lift (p : Passage h a D R ρ W) (hk : N ≤ m) (hz : z ∈ wide N) :
    extended h a W N z = extended h a W m z :=
  (p.patch ((index_le N z).trans hk) (index_in hz)).symm

theorem same_mark (p : Passage h a D R ρ W)
    (ht : Mark h a (projected h a W N) N J t)
    (hv : Mark h a (projected h a W m) m J v) : t = v := by
  rcases le_total N m with hk|hk
  · apply hv.unique _ (wide_mono hk ht.inside)
    rw [← ht.value,projected,projected,comp_apply,comp_apply,same_lift p hk ht.inside]
  symm
  apply ht.unique _ (wide_mono hk hv.inside)
  rw [← hv.value,projected,projected,comp_apply,comp_apply,same_lift p hk hv.inside]

theorem grow (p : Passage h a D R ρ W) (hk : N ≤ m)
    (h₁ : Bridge h a D W N n w z) : Bridge h a D W m n w z := by
  refine ⟨wide_mono hk h₁.left,wide_mono hk h₁.right,?_⟩
  rw [← same_lift p hk h₁.left,← same_lift p hk h₁.right]
  exact h₁.flight

theorem same_start (p : Passage h a D R ρ W)
    (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hm : (m:ℝ)+reserve R D ≤ a⁻¹.re)
    (h₁ : Bridge h a D W N n w z) (h₂ : Bridge h a D W m n w v) : z = v := by
  rcases le_total N m with hk|hk
  · exact (grow p hk h₁).unique p hm h₂
  exact h₁.unique p hn (grow p hk h₂)

theorem sample_eq {φ : ℂ → ℂ} (p : Passage h a D R ρ W)
    (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hm : (m:ℝ)+reserve R D ≤ a⁻¹.re)
    (ht : Mark h a (projected h a W N) N J t)
    (hv : Mark h a (projected h a W m) m J v)
    (hφ : Samples h a s n H D W N t φ)
    (hw : w ∈ CubicLog.strip) (hh : H+1 < s.re*w.im) (hc : panel s .a w ∈ collar)
    (hb : Bridge h a D W m n (w+v) z) :
    turn (angle h a s) * φ (panel s .a w) = criticalValue * cylinder s (z-v) := by
  obtain ⟨z',hz',he⟩ := hφ _ hw hh hc
  rw [same_mark p ht hv] at hz' he
  rwa [same_start p hn hm hz' hb] at he

end LeanLibrary.MarkedAtlas
