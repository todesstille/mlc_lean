module

public import LeanLibrary.ComplexDynamics.CylinderGerm.Result

/-! Lifting an entire marked list with two-sided control of each physical step. -/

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

structure Walk (p : PetalData f V) (s : ℂ) (F : ℂ → ℂ) (l : ℕ)
    (a x : ℂ) (n : ℕ) (τ : ℕ → ℕ) : Prop where
  start : τ 0 = 0
  marks : ∀ i ≤ n, sectionPoint p (f^[τ i] a) ∧ read p s (f^[τ i] a) = F^[i] x
  steps : ∀ i < n, ∃ d, τ (i+1) = τ i+d ∧ Step p s F l (f^[τ i] a) (f^[τ (i+1)] a) d

theorem empty (ha : sectionPoint p a) (hx : read p s a = x) (F : ℂ → ℂ) (l : ℕ) :
    Walk p s F l a x 0 (fun _ => 0) := by
  refine ⟨rfl,?_,by intros;omega⟩
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]
  exact ⟨ha,hx⟩

open LeanLibrary.FiniteCriticalLift

theorem Walk.extend (h : Walk p s F l a x n τ)
    (hy : sectionPoint p y) (he : read p s y = F (F^[n] x))
    (hd : Step p s F l (f^[τ n] a) y d) :
    Walk p s F l a x (n+1) (extendTime τ n d) ∧
    f^[extendTime τ n d (n+1)] a = y := by
  have hold (i : ℕ) (hi : i ≤ n) : extendTime τ n d i = τ i := ite_eq_left hi
  have ht : extendTime τ n d (n+1) = τ n+d := ite_eq_right (by omega)
  have hc : f^[extendTime τ n d (n+1)] a = y := by
    rw [ht,Nat.add_comm,iterate_add_apply,hd.path.endpoint]
  refine ⟨⟨by rw [hold 0 (by omega),h.start],?_,?_⟩,hc⟩
  · intro j hj
    rcases (Nat.le_succ_iff.mp hj) with hj'|rfl
    · rw [hold j hj'];exact h.marks _ hj'
    rw [hc,iterate_succ_apply'];exact ⟨hy,he⟩
  intro j hj
  by_cases h₁ : j < n
  · rw [hold j (by omega),hold (j+1) h₁]
    exact h.steps _ h₁
  have h₂ : j = n := by omega
  rw [h₂,hc,hold n le_rfl]
  exact ⟨d,ht,hd⟩

theorem build (h : HasSteps p s F S l) (ha : sectionPoint p a) (hx : read p s a = x)
    (ho : ∀ i < n, F^[i] x ∈ S \ {0}) :
    ∃ τ, Walk p s F l a x n τ := by
  induction n with
  | zero => exact ⟨_,empty ha hx F l⟩
  | succ n ih =>
    obtain ⟨τ,hτ⟩ := ih (fun i hi => ho i (by omega))
    obtain ⟨hy,he⟩ := hτ.marks n le_rfl
    obtain ⟨hs,hn⟩ := ho n (by omega)
    obtain ⟨y,hy',he',hd⟩ := h _ hs hn
    obtain ⟨d,hd'⟩ := hd _ hy he
    exact ⟨_,(hτ.extend hy' he' hd').1⟩

end LeanLibrary.CylinderOrbit
