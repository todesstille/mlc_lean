module

public import LeanLibrary.ComplexDynamics.UniformReturn.Uniform

/-! A uniform choice for both cylinder ends at fixed width deficit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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

/-- Once a depth is chosen, one angle radius works independently of the strip,
of the reference chart, and of the choice of normalized transport. -/
theorem uniform (r : ℝ) (n : ℕ) (hH : 10^13 ≤ H) :
    ∀ᶠ l : ℕ in atTop, ∃ δ > 0, ∀ h S a U B, Based h S → a ∈ ball (0:ℂ) δ →
      a ≠ 0 → |a.im| ≤ a.re → (l:ℝ) ≤ B → Ready h (source S a) a U B r n H →
      ∀ s, Sign s → Good h (source S a) a s U B l := by
  obtain ⟨_,_,_,_,_,_,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  filter_upwards [simultaneous r n hH] with l hl
  obtain ⟨δ,hδ,_,hp⟩ := q.radius (11000*l+4)
  refine ⟨min δ (1/((l:ℝ)+1)),by positivity,?_⟩
  intro h S a U B hb ha hn hw
  obtain ⟨hu,hd⟩ := lt_min_iff.mp (mem_ball.mp ha)
  exact hl _ _ _ _ _ hb (by simpa using hd.le) (hp _ (mem_ball.mpr hu) hn hw).2.2

end LeanLibrary.UniformReturn
