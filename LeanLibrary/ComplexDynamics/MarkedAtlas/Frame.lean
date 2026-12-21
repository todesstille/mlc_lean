module

public import LeanLibrary.ComplexDynamics.CollarExtension.Result

/-! Retain the high-end formula with the auxiliary strip length visible. -/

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

/-- The extra indices are precisely those needed to recover an analytic
formula near either end in moving parameter disks. -/
def Frame (h : ℂ → ℂ) (V : Set ℂ) (a : ℂ) (U : ℂ → ℂ) (B r : ℝ)
    (n : ℕ) (H D : ℝ) (W : ℂ → ℂ) (N : ℕ) (t : ℂ) :=
  ∃ (R ρ ε K : ℝ) (Z : ℂ → ℂ) (m : ℕ),
    Passage h a D R ρ W ∧ (N:ℝ)+reserve R D ≤ a⁻¹.re ∧ theta a D ⊆ liftDomain h a ∧
    Transport h Z a t (projected h a W N) U N m B ε ∧ Space a t B R r N m ∧
    HighTransit.Window a D r N n ∧ Band t r N n ∧ 0 ≤ D ∧ ‖t‖ ≤ K ∧
    2 ≤ B ∧ localDisk ⊆ V ∧ 0 < a.re ∧ NormalizedTransit.Normalized h a B U ∧
    H = threshold D n K

def Samples (h : ℂ → ℂ) (a s : ℂ) (n : ℕ) (H D : ℝ) (W : ℂ → ℂ) (N : ℕ) (t : ℂ)
    (φ : ℂ → ℂ) :=
  ∀ w ∈ CubicLog.strip, H+1 < s.re*w.im → panel s .a w ∈ collar →
    ∃ z, Bridge h a D W N n (w+t) z ∧
      turn (angle h a s) * φ (panel s .a w) = criticalValue * cylinder s (z-t)

def Marked (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (U : ℂ → ℂ) (B r : ℝ)
    (n : ℕ) (H : ℝ) (l : ℕ) :=
  ∀ D W N t, Frame h V a U B r n H D W N t →
    ∃ (E : Label → ℂ → ℂ) (φ : ℂ → ℂ), Full h V a s U B l E ∧
      Rotated s (angle h a s) (projection s E) φ ∧ NearEnd a (11000*l) (cell s) E ∧
      Samples h a s n H D W N t φ

theorem finish (hH : 10^13 ≤ H) (hs : Sign s)
    (hm : n ≤ l) (hr : 10*r ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (c : CompactPart h V a s U B H l E) (he : NearEnd a (5003*(l/10)) (bounded s H) E) :
    Marked h V a s U B r n H l := by
  intro D W N t h₀
  obtain ⟨R,ρ,ε,K,Z,m,p,hn,hv,d,q,win,b,hD,hk,hB,hV,ha,du,rfl⟩ := h₀
  have e : Room a t B r := ⟨q.large,by linarith [q.interior,Nat.cast_nonneg (α := ℝ) m]⟩
  obtain ⟨hf,hL⟩ := create p hn hv win d e b hD hk hB hm ht hV hs du c
  have hφ := hf.rotation p hn win b ha hL
  refine ⟨_,_,hf,hφ,?_,?_⟩
  · have high := both_ends p hn hv win d e b hD hk hB hm ht
    intro i w hw
    unfold splice
    split_ifs with hh
    · linarith [he i w ⟨hw,hh⟩,Nat.cast_nonneg (α := ℝ) l]
    have hhi : threshold D n K ≤ |w.im| := by
      rw [← CylinderEnd.height hs]
      linarith [le_abs_self (s.re*w.im)]
    linarith [(high.position _ hw.1 hhi).1,Nat.cast_nonneg (α := ℝ) l]
  intro w hw hh hc
  have hw' : w ∈ cell s .a := ⟨hw,by linarith,Or.inr rfl⟩
  have hhi : threshold D n K ≤ |w.im| := by
    rw [← CylinderEnd.height hs]
    linarith [le_abs_self (s.re*w.im)]
  have he' := (sufficient b hw hD hk hhi).2
  obtain ⟨hb,_⟩ := high_start p hn win he'
  refine ⟨_,hb,?_⟩
  rw [angle,← hφ.marked .a w hw' hc,PerturbedAtlas.projection,splice,ite_eq_right hh.not_ge,
    (entry_pad p hn win he' hm ht).1]
  exact congrArg (criticalValue * ·) ((cylinder_eq hs).mpr (Or.inl ⟨l-n,rfl⟩))

theorem Marked.extend (h₀ : Based h S)
    (hf : Marked h (source S a) a s U B r n H l)
    (hn : l ≤ m) (ht : 11000*(m:ℝ)+4 ≤ a⁻¹.re) :
    Marked h (source S a) a s U B r n H m := by
  induction m,hn using Nat.le_induction with
  | base => exact hf
  | succ k hk ih =>
    rw [Nat.cast_succ] at ht
    intro D W N t h₁
    obtain ⟨E,φ,hf,hr,he,hg⟩ := ih (by linarith) D W N t h₁
    obtain ⟨hf',hh,he'⟩ := back h₀ hf he (by linarith)
    exact ⟨_,φ,hf',by rw [hh];exact hr,he',hg⟩

end LeanLibrary.MarkedAtlas
