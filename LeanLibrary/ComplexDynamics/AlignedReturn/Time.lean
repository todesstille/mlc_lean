module

public import LeanLibrary.ComplexDynamics.AlignedReturn.Adjacent

/-! The marked physical time bounds every possible integer shift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AlignedReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable (d : Charts f S A j g G H) (hs : Sign s)

include d in
theorem forward (hw : w ∈ target) (n : ℕ) :
    f^[n] (physical j w) = physical j (w + n) ∧ w + n ∈ target := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [iterate_succ_apply',ih.1,d.physical_map.add _ ih.2,Nat.cast_succ,← add_assoc]
    exact ⟨rfl,by simp [target];linarith [(show 1 ≤ w.re from hw), Nat.cast_nonneg (α := ℝ) n]⟩

include d hs in
theorem time_eq (i k : Label) (hw : w ∈ rectangle) (hv : v ∈ rectangle) (n : ℕ)
    (he : block j g G H s i w = g^[n] (block j g G H s k v)) : v = w + n := by
  have hx := d.inverse.branch.physical n (block_in d hs k hv)
  rw [← he] at hx
  have h := (forward d hw.1 n).1
  rw [← two_steps d hs i hw,← iterate_succ_apply,iterate_succ_apply',← iterate_succ_apply (n := n),iterate_succ_apply',hx,two_steps d hs k hv] at h
  exact d.physical_map.injective hv.1 (forward d hw.1 n).2 h

include d hs in
theorem shifts (i k : Label) (hw : w ∈ rectangle) (hv : v ∈ rectangle) :
    (∃ n : ℕ, block j g G H s i w = g^[n] (block j g G H s k v)) ↔
      (v = w ∧ Same i k w) ∨ (v = w + 1 ∧ Across s i k w) := by
  constructor
  · rintro ⟨n,h⟩
    have e := time_eq d hs i k hw hv n h
    have hn : n ≤ 1 := by
      have hh := hv.2.1
      rw [e,add_re,natCast_re] at hh
      exact_mod_cast (show (n : ℝ) ≤ 1 by linarith [hw.1])
    interval_cases n
    · simp only [Nat.cast_zero,add_zero] at e
      subst v
      exact Or.inl ⟨rfl,(same_level d hs i k hw).mp h⟩
    · rw [Nat.cast_one] at e
      subst v
      exact Or.inr ⟨rfl,(adjacent d hs i k hw hv).mp h⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨0,(same_level d hs i k hw).mpr h⟩
    · exact ⟨1,(adjacent d hs i k hw hv).mpr h⟩

end LeanLibrary.AlignedReturn
