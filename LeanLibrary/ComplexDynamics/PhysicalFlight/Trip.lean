module

public import LeanLibrary.ComplexDynamics.EndMultiplier.Result

public import LeanLibrary.ComplexDynamics.NormalizedTransit.Result

/-! Univalent flights in the local disk. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalFlight

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

/-- Both endpoints and all intermediate points belong to the same univalence disk. -/
structure Trip (h : ℂ → ℂ) (a : ℂ) (n : ℕ) (x y : ℂ) : Prop where
  last : (twist h (turn a))^[n] x = y
  stays : ∀ i ≤ n, (twist h (turn a))^[i] x ∈ localDisk

theorem Trip.initial (p : Trip h a n x y) : x ∈ localDisk := p.stays 0 (Nat.zero_le n)

theorem Trip.terminal (p : Trip h a n x y) : y ∈ localDisk := p.last ▸ p.stays n le_rfl

theorem Trip.join (p : Trip h a m x y) (q : Trip h a n y z) : Trip h a (m+n) x z := by
  refine ⟨by rw [add_comm,iterate_add_apply,p.last,q.last],?_⟩
  intro i hi
  by_cases hm : i ≤ m
  · exact p.stays i hm
  rw [← Nat.sub_add_cancel (by omega : m ≤ i),iterate_add_apply,p.last]
  exact q.stays _ (by omega)

theorem Trip.cut (p : Trip h a n x y) (hm : m ≤ n) :
    Trip h a m x ((twist h (turn a))^[m] x) ∧
    Trip h a (n-m) ((twist h (turn a))^[m] x) y :=
  ⟨⟨rfl,fun _ hi => p.stays _ (hi.trans hm)⟩,
    ⟨by rw [← iterate_add_apply,Nat.sub_add_cancel hm,p.last],fun i hi => by
      rw [← iterate_add_apply];exact p.stays _ (by omega)⟩⟩

theorem Trip.unique (p : Trip h a n x z) (q : Trip h a n y z) (hi : Input h a) : x = y := by
  induction n generalizing z with
  | zero => exact p.last.trans q.last.symm
  | succ n ih =>
    obtain ⟨b,_⟩ := p.cut (Nat.le_succ n)
    obtain ⟨c,_⟩ := q.cut (Nat.le_succ n)
    have he := (twisted_local_inj hi) b.terminal c.terminal
      (by rw [← iterate_succ_apply' (twist h (turn a)) n,← iterate_succ_apply' (twist h (turn a)) n,p.last,q.last])
    exact ih b (he.symm ▸ c)

theorem Trip.cancel (p : Trip h a (n+m) x z) (q : Trip h a m y z) (hi : Input h a) :
    Trip h a n x y := by
  obtain ⟨b,c⟩ := p.cut (by omega : n ≤ n+m)
  rw [Nat.add_sub_cancel_left] at c
  exact ⟨c.unique q hi,b.stays⟩

theorem project_flight (p : Passage h a D R ρ W) (hv : theta a D ⊆ liftDomain h a)
    (b : Flight h a D n x y) :
    Trip h a n (tau a (fixedPt h a) x) (tau a (fixedPt h a) y) := by
  refine ⟨b.project p,?_⟩
  intro i hi
  have bi : Flight h a D i x ((liftMap h a)^[i] x) :=
    ⟨rfl,fun _ h => b.stays _ (h.trans hi)⟩
  rw [bi.project p]
  exact (hv (b.stays i hi)).2

theorem project_bridge (p : Passage h a D R ρ W) (hv : theta a D ⊆ liftDomain h a)
    (b : Bridge h a D W N n w z) :
    Trip h a n (projected h a W N z) (projected h a W N w) := by
  have hb := project_flight p hv b.flight
  rw [CylinderProjection.period p.control.input.nonzero] at hb
  exact hb

end LeanLibrary.PhysicalFlight
