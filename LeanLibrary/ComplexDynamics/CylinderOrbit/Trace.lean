module

public import LeanLibrary.ComplexDynamics.CylinderOrbit.Walk

/-! Full punctured trajectories, composition of germs, and the two clocks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderOrbit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CylinderGerm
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

variable {p : PetalData f V} {F : ℂ → ℂ} {τ : ℕ → ℕ} {d i : ℕ}

theorem Walk.initial (w : Walk p s F l a x n τ) : sectionPoint p a ∧ read p s a = x := by
  simpa only [w.start,iterate_zero_apply] using w.marks 0 (Nat.zero_le n)

theorem Walk.trace (w : Walk p s F l a x n τ) (hi : i ≤ n) :
    Segment f (V \ {0}) a (τ i) ∧
    ∀ᶠ z in 𝓝 a, F^[i] (read p s z) = read p s (f^[τ i] z) := by
  induction i with
  | zero =>
    rw [w.start]
    refine ⟨?_,Eventually.of_forall fun _ => rfl⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj,iterate_zero_apply]
    have ha := w.initial.1.1
    exact ⟨p.domain ha,fun e => p.excludes ((show a = 0 from e) ▸ ha)⟩
  | succ i ih =>
    obtain ⟨d,hd,hstep⟩ := w.steps i hi
    obtain ⟨hp,hg⟩ := ih (by omega)
    have hcont : ContinuousAt (f^[τ i]) a :=
      (segment_analytic p.analytic (fun j hj => (hp j hj).1)).continuousAt
    rw [hd]
    refine ⟨(travel_add (x := a) (n := τ i) ⟨rfl,hp⟩ hstep.path).path,?_⟩
    filter_upwards [hg,hcont.eventually hstep.germ] with z h₁ h₂
    rw [iterate_succ_apply',h₁,Nat.add_comm,iterate_add_apply,h₂]

theorem Walk.increment (w : Walk p s F l a x n τ) (hi : i < n) :
    τ i < τ (i+1) ∧ p.width - 1 < (τ (i+1):ℝ) - τ i ∧
    (τ (i+1):ℝ) - τ i ≤ p.width - 2 + l := by
  obtain ⟨d,hd,hstep⟩ := w.steps i hi
  rw [hd,Nat.cast_add,add_sub_cancel_left]
  exact ⟨by have := hstep.positive;omega,hstep.duration (w.marks i hi.le).1⟩

theorem Walk.total (w : Walk p s F l a x n τ) (hi : i ≤ n) :
    i ≤ τ i ∧ (i:ℝ)*(p.width-1) ≤ τ i ∧ (τ i:ℝ) ≤ i*(p.width-2+l) := by
  induction i with
  | zero => simp [w.start]
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃⟩ := w.increment (show i < n from hi)
    obtain ⟨h₄,h₅,h₆⟩ := ih (by omega)
    rw [Nat.cast_succ,add_mul,add_mul]
    exact ⟨by omega,by linarith,by linarith⟩

end LeanLibrary.CylinderOrbit
