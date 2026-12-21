module

public import LeanLibrary.ComplexDynamics.LocatedReturn.Compact

/-! Combine geometry, the exact rotation factors, and a uniform bound on the loss of width. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocatedReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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

/-- The constants r,n,H are fixed before choosing the final (larger) depth. -/
def Ready (h : ℂ → ℂ) (V : Set ℂ) (a : ℂ) (U : ℂ → ℂ) (B r : ℝ) (n : ℕ) (H : ℝ) :=
  ∃ (D R ρ ε K : ℝ) (W Z : ℂ → ℂ) (N m : ℕ) (t : ℂ),
    Passage h a D R ρ W ∧ (N:ℝ)+reserve R D ≤ a⁻¹.re ∧ theta a D ⊆ liftDomain h a ∧
    Transport h Z a t (projected h a W N) U N m B ε ∧ Space a t B R r N m ∧
    HighTransit.Window a D r N n ∧ Band t r N n ∧ 0 ≤ D ∧ ‖t‖ ≤ K ∧
    2 ≤ B ∧ localDisk ⊆ V ∧ 0 < a.re ∧ NormalizedTransit.Normalized h a B U ∧
    H = threshold D n K

def angle (h : ℂ → ℂ) (a s : ℂ) := if s = 1 then a⁻¹ else (beta h a)⁻¹

def Good (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (U : ℂ → ℂ) (B : ℝ) (l : ℕ) :=
  ∃ (E : Label → ℂ → ℂ) (φ : ℂ → ℂ), Full h V a s U B l E ∧
    Rotated s (angle h a s) (projection s E) φ ∧ NearEnd a (11000*l) (cell s) E

theorem Ready.data (h₀ : Ready h V a U B r n H) :
    Input h a ∧ NormalizedTransit.Normalized h a B U ∧ 2 ≤ B ∧ localDisk ⊆ V := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,_,_,_,_,_,_,_,_,hb,hv,_,hu,_⟩ := h₀
  exact ⟨p.control.input,hu,hb,hv⟩

theorem Ready.prepare (h₀ : Ready h V a U B r n H) (hr : 10*r ≤ l)
    (ht : 10000*(r+l) ≤ a⁻¹.re) : Prepared h a U B (l/10) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,hn,hv,d,q,_⟩ := h₀
  refine ⟨_,_,_,_,_,_,_,_,_,p,hn,hv,d,?_⟩
  have hh : r ≤ l/10 := by linarith
  exact ⟨q.budget.trans hh,q.reserve.trans hh,q.large.trans hh,by linarith [q.deficit],
    by linarith [Nat.cast_nonneg (α := ℝ) l,q.budget,tolerance_pos],by linarith [q.interior]⟩

theorem Ready.finish (h₀ : Ready h V a U B r n H) (hs : Sign s)
    (hm : n ≤ l) (hr : 10*r ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (c : CompactPart h V a s U B H l E) (he : NearEnd a (5003*(l/10)) (bounded s H) E) :
    Good h V a s U B l := by
  obtain ⟨D,R,ρ,ε,K,W,Z,N,m,t,p,hn,hv,d,q,win,b,hD,hk,hB,hV,ha,du,rfl⟩ := h₀
  have e : Room a t B r := ⟨q.large,by linarith [q.interior,Nat.cast_nonneg (α := ℝ) m]⟩
  obtain ⟨hf,hL⟩ := create p hn hv win d e b hD hk hB hm ht hV hs du c
  refine ⟨_,_,hf,hf.rotation p hn win b ha hL,?_⟩
  have high := both_ends p hn hv win d e b hD hk hB hm ht
  intro i w hw
  unfold splice
  split_ifs with hh
  · linarith [he i w ⟨hw,hh⟩,Nat.cast_nonneg (α := ℝ) l]
  have hhi : threshold D n K ≤ |w.im| := by
    rw [← CylinderEnd.height hs]
    linarith [le_abs_self (s.re*w.im)]
  linarith [(high.position _ hw.1 hhi).1,Nat.cast_nonneg (α := ℝ) l]

end LeanLibrary.LocatedReturn
