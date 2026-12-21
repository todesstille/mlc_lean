module

public import LeanLibrary.ComplexDynamics.SectorAtlas.Budget

/-! Realize the low and high charts on the same transported strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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

theorem include_disk (hb : Based h S) (hi : Input h a) : localDisk ⊆ source S a := by
  intro z hz
  have ht := (window_bounds hi.window_mem).2.2.1
  apply hb.contains
  rw [mem_ball_zero_iff,norm_mul]
  have hi : ‖z‖ < (1/1000000)/4 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

theorem positive (hn : a ≠ 0) (hs : |a.im| ≤ a.re) : 0 < a.re := by
  by_contra! h
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  exact hn (Complex.ext (by simp;linarith) (by simp;linarith))

variable {D₀ r₀ R₀ η : ℝ}

theorem prepare (q : Parameters D₀ r₀ R₀ η ρ D R)
    (c : Budget R C J r n) (hb : Based h S) (ha : a ∈ ball (0:ℂ) r₀)
    (hn : a ≠ 0) (hs : |a.im| ≤ a.re)
    (ht : 32*R ≤ a⁻¹.re) (hwide : 10000*r ≤ a⁻¹.re) (hc : 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re)
    (hN : a⁻¹.re-C-2 ≤ (N:ℝ)) (hj : J+2 ≤ N) (hu : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (he : B = a⁻¹.re-(C+J+3)) (hw : 3 ≤ B)
    (hm : Mark h a (projected h a (initial h a R) N) N J t)
    (hd : Transport h Z a t (projected h a (initial h a R) N) U N (J+1) B ε)
    (hU : NormalizedTransit.Normalized h a B U) :
    Ready h (source S a) a U B r n (threshold D n (markSize J)) := by
  have hpos := positive hn hs
  have p := q.start hb.base ha ⟨hn,hs.trans (le_abs_self _)⟩ ht
  have hθ := (theta_mono (a := a) q.exclusion).trans (q.setup.provides h hb.base a ha hn).valid
  obtain ⟨hsp,hwin,hbnd,hk⟩ := c.fit hwide hc hN hj hm
  rw [← he] at hsp
  exact ⟨_,_,_,_,_,_,_,_,_,_,p,hu,hθ,hd,hsp,hwin,hbnd,q.setup.size.le.trans q.exclusion,
    hk,by linarith,include_disk hb p.control.input,hpos,hU,rfl⟩

end LeanLibrary.SectorAtlas
