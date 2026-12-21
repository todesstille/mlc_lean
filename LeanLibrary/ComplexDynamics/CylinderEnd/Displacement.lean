module

public import LeanLibrary.ComplexDynamics.CylinderEnd.Cell

/-! Displacement on the full panels, including the infinite end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderEnd

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable (d : Charts f S A j g G H) (hs : Sign s) {i k : Label}

include d hs in
theorem lift_mem (hw : w ∈ cell s i) : lift j g G H s i w ∈ X := by
  by_cases hn : w ∈ rectangle
  · rw [low_lift hn];exact block_in d hs i hn
  obtain ⟨hh,rfl⟩ := high hs hw hn
  have ht : 2 < s.re*w.im := by linarith
  rw [high_lift d hs hw.1 ht]
  exact d.inverse.branch.maps (d.inverse.branch.maps (enter d hs hw.1 ht).1)

include d hs in
theorem lift_time (hw : w ∈ cell s i) : f (f (lift j g G H s i w ^ 2)) = physical j w := by
  by_cases hn : w ∈ rectangle
  · rw [low_lift hn,two_steps d hs i hn]
  obtain ⟨hh,rfl⟩ := high hs hw hn
  have ht : 2 < s.re*w.im := by linarith
  have he := (enter d hs hw.1 ht).1
  rw [high_lift d hs hw.1 ht,entry,d.inverse.branch.equation _ (d.inverse.branch.maps he),
    d.inverse.branch.equation _ he,side_sq hs]
  rfl

include d hs in
theorem shift_time (hw : w ∈ cell s i) (hv : v ∈ cell s k) (n : ℕ)
    (he : lift j g G H s i w = g^[n] (lift j g G H s k v)) : v = w+n := by
  have hx := d.inverse.branch.physical n (lift_mem d hs hv)
  rw [← he] at hx
  have h := (forward d hw.1.1 n).1
  rw [← lift_time d hs hw,← iterate_succ_apply,iterate_succ_apply',
    ← iterate_succ_apply (n := n),iterate_succ_apply',hx,lift_time d hs hv] at h
  exact d.physical_map.injective hv.1.1 (forward d hw.1.1 n).2 h

include d hs in
theorem full_shifts (hw : w ∈ cell s i) (hv : v ∈ cell s k) :
    (∃ n : ℕ, lift j g G H s i w = g^[n] (lift j g G H s k v)) ↔
      (v = w ∧ Same i k w) ∨ (v = w + 1 ∧ Across s i k w) := by
  by_cases he : v.im = w.im
  · have hb := same_band hw.1 hv.1 he
    by_cases hn : w ∈ rectangle
    · have h := hb.mpr hn
      rw [low_lift hn,low_lift h,shifts d hs i k hn h]
    obtain ⟨hw',rfl⟩ := high hs hw hn
    obtain ⟨hv',rfl⟩ := high hs hv (mt hb.mp hn)
    have ht : 2 < s.re*w.im := by linarith
    have hc : Across s .a .a w := Or.inl ⟨by linarith,Or.inl ⟨rfl,rfl⟩⟩
    simp only [Same,hc,true_or,and_true]
    constructor
    · rintro ⟨n,h⟩
      exact (ordered hw.1 hv.1).mp ⟨n,eq_sub_iff_add_eq.mpr (shift_time d hs hw hv n h).symm⟩
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · refine ⟨1,?_⟩
        rw [high_lift d hs hw.1 ht,high_lift d hs hv.1 (by linarith)]
        exact entry_add d hs hw.1 hv.1 ht
  · constructor
    · rintro ⟨n,h⟩;exact False.elim (he (by rw [shift_time d hs hw hv n h];simp))
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact False.elim (he (by simp [h]))

end LeanLibrary.CylinderEnd
