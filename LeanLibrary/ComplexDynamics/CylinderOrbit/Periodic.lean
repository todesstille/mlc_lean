module

public import LeanLibrary.ComplexDynamics.CylinderOrbit.Trace

/-! Periodic orbits, complex multipliers and critical segments for either sign. -/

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

structure Lift (p : PetalData f V) (s : ℂ) (F : ℂ → ℂ) (l : ℕ)
    (a x : ℂ) (n : ℕ) (τ : ℕ → ℕ) : Prop extends Walk p s F l a x n τ where
  positive : 0 < τ n
  closed : f^[τ n] a = a
  multiplier : deriv (f^[τ n]) a = deriv (F^[n]) x

theorem multiplier (w : Walk p s F l a x n τ) (hs : Sign s)
    (hF : AnalyticOnNhd ℂ F S) (hr : Returns F S x n) (ha : f^[τ n] a = a) :
    deriv (f^[τ n]) a = deriv (F^[n]) x := by
  obtain ⟨hp,hg⟩ := w.trace le_rfl
  have hf : AnalyticAt ℂ (f^[τ n]) a :=
    segment_analytic p.analytic (fun j hj => (hp j hj).1)
  have hF' : AnalyticAt ℂ (F^[n]) (read p s a) := by
    rw [w.initial.2]
    exact segment_analytic hF (return_segment hr)
  obtain ⟨hl,hd⟩ := CylinderGerm.regular hs w.initial.1.1
  have he := germ_chain_rule hf hF' hl ha hg
  rw [w.initial.2] at he
  exact cancel_coordinate hd he

theorem periodic (hs : Sign s) (h : HasSteps p s F S l) (hF : AnalyticOnNhd ℂ F S)
    (hr : Returns F S x n) : ∃ a τ, Lift p s F l a x n τ := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hr.positive).elim
  | succ n =>
    obtain ⟨ht,hn⟩ := hr.orbit n (by omega)
    obtain ⟨a,ha,he,hstep⟩ := h _ ht hn
    have hc : read p s a = x := by rw [he,← iterate_succ_apply' F n x,hr.closed]
    obtain ⟨τ,hτ⟩ := build h ha hc (n := n) (fun i hi => hr.orbit i (by omega))
    obtain ⟨hy,hx⟩ := hτ.marks n le_rfl
    obtain ⟨d,hd⟩ := hstep _ hy hx
    obtain ⟨w,hcl⟩ := hτ.extend ha he hd
    exact ⟨a,_,w,hr.positive.trans_le (w.total le_rfl).1,hcl,multiplier w hs hF hr hcl⟩

theorem critical (hs : Sign s) (h : HasSteps p s F S l)
    (ho : ∀ i < n, F^[i] criticalValue ∈ S \ {0}) :
    ∃ τ, Walk p s F l criticalValue criticalValue n τ := by
  have ha : sectionPoint p criticalValue :=
    ⟨p.value,by rw [p.normalize];norm_num [CubicLog.strip]⟩
  exact build h ha (read_mark p hs) ho

end LeanLibrary.CylinderOrbit
