module

public import LeanLibrary.ComplexDynamics.AlignedReturn.Level

/-! Gluing along the vertical edges, with both orientations. -/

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

/-- The oriented gluing table. A zero height allows both pairings. -/
def Across (s : ℂ) (i k : Label) (w : ℂ) : Prop :=
  (0 ≤ s.re*w.im ∧ (i = .a ∧ k = .a ∨ i = .b ∧ k = .c)) ∨
  (s.re*w.im ≤ 0 ∧ (i = .a ∧ k = .c ∨ i = .b ∧ k = .a))

variable (d : Charts f S A j g G H) (hs : Sign s)

include hs in
theorem zero_height (hx : w.re = 1) : s.re*w.im = 0 ↔ w = 1 := by
  rcases hs with rfl|rfl <;> simp [Complex.ext_iff,hx]

include d hs in
theorem across_middle (i : Label) (hw : w ∈ rectangle) (hu : w + 1 ∈ rectangle) :
    block j g G H s i w ≠ g (block j g G H s .b (w + 1)) := by
  intro h
  have e := two_steps d hs i hw
  rw [h,d.inverse.branch.equation _ (block_in d hs _ hu),first_step d hs _ hu,
    ite_eq_left rfl] at e
  have hn := (merge d hu).mp (e.trans (d.seam hw.1).symm)
  have := congrArg Complex.re hn
  simp at this
  linarith [hw.1]

include d hs in
theorem across_positive (hw : w ∈ rectangle) (hx : w.re = 1)
    (ht : 0 ≤ s.re*w.im) :
    g (block j g G H s .a (w + 1)) = block j g G H s .a w ∧
    g (block j g G H s .c (w + 1)) = block j g G H s .b w := by
  have hn : w ≠ 2 := by intro h;rw [h] at hx;norm_num at hx
  have ha := (along_edge d hw hx hs).1.mpr ht
  have hc := (along_edge d hw hx (flip hs)).2.mpr (by rw [neg_re,neg_mul];linarith)
  rw [main_step d hs hw hn,block,block,block,ha,hc]
  exact ⟨rfl,rfl⟩

include d hs in
theorem across_negative (hw : w ∈ rectangle) (hx : w.re = 1)
    (ht : s.re*w.im ≤ 0) :
    g (block j g G H s .a (w + 1)) = block j g G H s .b w ∧
    g (block j g G H s .c (w + 1)) = block j g G H s .a w := by
  have hn : w ≠ 2 := by intro h;rw [h] at hx;norm_num at hx
  have ha := (along_edge d hw hx hs).2.mpr ht
  have hc := (along_edge d hw hx (flip hs)).1.mpr (by rw [neg_re,neg_mul];linarith)
  rw [main_step d hs hw hn,block,block,block,ha,hc]
  exact ⟨rfl,rfl⟩

include d hs in
theorem adjacent (i k : Label) (hw : w ∈ rectangle) (hu : w + 1 ∈ rectangle) :
    block j g G H s i w = g (block j g G H s k (w + 1)) ↔ Across s i k w := by
  have hx : w.re = 1 := by
    have := hu.2.1
    rw [add_re,one_re] at this
    linarith [hw.1]
  have hn : w ≠ 2 := by intro h;rw [h] at hx;norm_num at hx
  rcases le_total 0 (s.re*w.im) with ht|ht
  · obtain ⟨ha,hc⟩ := across_positive d hs hw hx ht
    have he : s.re*w.im ≤ 0 ↔ w = 1 := by
      rw [← zero_height hs hx];exact ⟨fun h => le_antisymm h ht,le_of_eq⟩
    cases k <;> cases i <;>
      simp only [ha,hc,same_level d hs _ _ hw,across_middle d hs _ hw hu,Across,Same,he,ht] <;>
      simp [hn]
  · obtain ⟨ha,hc⟩ := across_negative d hs hw hx ht
    have he : 0 ≤ s.re*w.im ↔ w = 1 := by
      rw [← zero_height hs hx];exact ⟨fun h => le_antisymm ht h,fun h => le_of_eq h.symm⟩
    cases k <;> cases i <;>
      simp only [ha,hc,same_level d hs _ _ hw,across_middle d hs _ hw hu,Across,Same,he,ht] <;>
      simp [hn]

end LeanLibrary.AlignedReturn
