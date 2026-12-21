module

public import LeanLibrary.ComplexDynamics.HighTransit.Bridge

/-! Marked high returns on both tails without a bound on the absolute height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- A common window for re-entry, for all heights and all angles in the sector. -/
structure Window (a : ℂ) (D r : ℝ) (N n : ℕ) : Prop where
  budget : 8*tolerance+4 ≤ r
  deficit : a⁻¹.re ≤ N+r
  room : 10000*r ≤ a⁻¹.re
  upper : (n:ℝ) ≤ 100*r
  clearance : 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re

def eligible (D r : ℝ) (N n : ℕ) (w : ℂ) :=
  w ∈ wide N ∧ 4*r+(index N w:ℝ) ≤ n ∧ 12*(D+2*(n:ℝ)+2) ≤ |w.im|

theorem high_bridge (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (b : Window a D r N n) (hw : eligible D r N n w) :
    ∃ z, Bridge h a D W N n w z ∧ a⁻¹.re-5002*r ≤ z.re ∧ z.re ≤ a⁻¹.re-r ∧
      ‖z-(w+a⁻¹)‖ ≤ 230*r := by
  let k := index N w
  have hk : (k:ℝ) ≤ n := by linarith [hw.2.1,b.budget,tolerance_pos]
  have hk' : k ≤ n := by exact_mod_cast hk
  let m := n-k
  have hm : (m:ℝ) = n - (k:ℝ) := Nat.cast_sub hk'
  have hs : w-k ∈ strip := slice_strip (index_in hw.1)
  have he : |(w-(k:ℂ)).im| = |w.im| := by simp
  obtain ⟨z,hz,hf,hl,hr,hd⟩ := from_seam p hn hs b.budget b.deficit b.room
    (by linarith [hw.2.1] : 4*r ≤ (m:ℝ)) (by linarith [b.upper,Nat.cast_nonneg (α := ℝ) k])
    (by linarith [b.clearance,Nat.cast_nonneg (α := ℝ) k])
    (by rw [he];linarith [hw.2.2,Nat.cast_nonneg (α := ℝ) k])
  refine ⟨z,⟨hw.1,hz,?_⟩,hl,hr,?_⟩
  · have h := hf.join ((path_flight p hs (limit_index hn (index_le N w))).translate p)
    rw [show m+k = n from Nat.sub_add_cancel hk'] at h
    exact h
  · have hh := norm_sub_le (z-(w-k+a⁻¹)) (k:ℂ)
    rw [show z-(w-k+a⁻¹)-(k:ℂ)=z-(w+a⁻¹) by ring,norm_natCast] at hh
    linarith [b.upper]

theorem high_unique (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (b : Window a D r N n) (hw : eligible D r N n w) :
    ∃! z, Bridge h a D W N n w z := by
  obtain ⟨z,hz,_⟩ := high_bridge p hn b hw
  exact ⟨z,hz,fun _ hy => hy.unique p hn hz⟩

end LeanLibrary.HighTransit
