module

public import LeanLibrary.ComplexDynamics.SectorAtlas.Provide

/-! A marked petal and two return maps on a common strip. -/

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

/-- The extension at the left boundary retains the same inverse coordinate
on the entire part of the strip used to define both returns. -/
structure Built (h : ℂ → ℂ) (S : Set ℂ) (a : ℂ) (B : ℝ) (l : ℕ)
    (P : FatouStrip.PetalData (twist h (turn a)) (source S a)) : Prop where
  base : Based h S
  width : P.width = B-1
  realized : Realized h S a P
  atlas : ∃ U, (∀ w : ℂ, 1 ≤ w.re → P.inv w = U w) ∧ Clear h a B U ∧
    ∀ s, Sign s → Good h (source S a) a s U B l

/-- Uniform width loss, uniform return depth, both signs. The angle radius
may shrink if a larger depth or a wider strip is requested. -/
theorem sector_atlas :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0,
      ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
        ∃ P, M ≤ P.width ∧ Built h S a (a⁻¹.re-C) l P := by
  obtain ⟨C,hC,r,n,H,hH,h⟩ := provide
  refine ⟨C,hC,?_⟩
  filter_upwards [UniformReturn.uniform r n hH] with l hl
  obtain ⟨e,he,hg⟩ := hl
  intro M
  obtain ⟨d,hd,hp⟩ := h (max (M+1) l)
  refine ⟨min e d,by positivity,?_⟩
  intro f S hf a ha hn hs
  obtain ⟨hw,U,hr,hc⟩ := hp f S hf a (ball_subset_ball (min_le_right _ _) ha) hn hs
  obtain ⟨hm,hl'⟩ := max_le_iff.mp hw
  obtain ⟨G,hG⟩ := principal_exists hf
  obtain ⟨P,hP,hE,hR⟩ := realize hc hG
  refine ⟨P,by linarith,hf,hP,hR,U,?_,hc,
    hg _ _ _ _ _ hf (ball_subset_ball (min_le_left _ _) ha) hn hs hl' hr⟩
  intro w hw
  rw [hE,right_value hw]

variable {p : FatouStrip.PetalData (twist h (turn a)) (source S a)}

/-- Exact projected return over the full collar with a punctured physical
orbit, on the very same petal used to mark the critical value. -/
theorem Built.lift (d : Built h S a B l p) (hs : Sign s) :
    ∃ φ, ParabolicReturn.Normalized φ ∧
      ∀ x, turn (-(angle h a s)) * x ∈ φ '' collar → x ≠ 0 →
      ∃ z w : ℂ, 3 ≤ z.re ∧ z.re+1 ≤ p.width ∧ a⁻¹.re-11000*l ≤ z.re ∧
        w ∈ CubicLog.strip ∧ x = criticalValue * cylinder s z ∧
        twist (restriction φ) (turn (-(angle h a s))) x = criticalValue * cylinder s w ∧
        Travel (twist h (turn a)) (source S a) l (p.inv z) (p.inv w) := by
  obtain ⟨U,hu,_,hg⟩ := d.atlas
  obtain ⟨E,φ,hF,hφ,he⟩ := hg s hs
  refine ⟨φ,hφ.normal,?_⟩
  intro x hx hn
  obtain ⟨i,w,hw,_,hz,hx',hy,hp⟩ := hF.resolve hφ hx hn
  refine ⟨E i w,w,hz.1,by linarith [hz.2,d.width],he _ _ hw,hw.1,hx',hy,?_⟩
  rw [hu _ (by linarith [hz.1]),hu _ hw.1.1]
  exact hp

end LeanLibrary.SectorAtlas
