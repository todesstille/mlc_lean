module

public import LeanLibrary.ComplexDynamics.AlignedReturn.Blocks

/-! Same-level identifications. -/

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

/-- The two ramification points at the ends of the horizontal diameter. -/
def Same (i k : Label) (w : ℂ) : Prop :=
  i = k ∨ ((i = .a ∧ k = .b ∨ i = .b ∧ k = .a) ∧ w = 1) ∨
    ((i = .a ∧ k = .c ∨ i = .c ∧ k = .a) ∧ w = 2)

variable (d : Charts f S A j g G H) (hs : Sign s)

include d in
theorem merge (hw : w ∈ rectangle) :
    H (physical j w) = G (physical j w) ↔ w = 1 := by
  rw [d.inverse.coalesce _ (d.toData.band hw),← d.physical_map.marked]
  exact ⟨fun h => d.physical_map.injective hw.1 (by simp [target]) h,congrArg _⟩

include d hs in
theorem main_step (hw : w ∈ rectangle) (hn : w ≠ 2) :
    block j g G H s .a w = g (SheetVertex.side j G s w) := by
  rw [block,d.sheet hs hw hn]
  rcases hs with rfl|rfl <;> simp

include d hs in
theorem meet_first (hw : w ∈ rectangle) :
    block j g G H s .a w = block j g G H s .b w ↔ w = 1 := by
  constructor
  · intro h
    have e := first_step d hs .b hw
    rw [← h,first_step d hs .a hw] at e
    exact (merge d hw).mp e.symm
  · intro h
    rw [main_step d hs hw (by rw [h];norm_num),block,SheetVertex.side,SheetVertex.side,SheetVertex.line,SheetVertex.line,
      (merge d hw).mpr h]

include d hs in
theorem meet_second (hw : w ∈ rectangle) :
    block j g G H s .a w = block j g G H s .c w ↔ w = 2 := by
  have hn : s ≠ -s := by rcases hs with rfl|rfl <;> norm_num
  rw [block,block,mul_right_inj' (sign_ne hs),d.tiles_equal hs (flip hs) hw hw]
  simp [hn]

include d hs in
theorem disjoint (hw : w ∈ rectangle) :
    block j g G H s .b w ≠ block j g G H s .c w := by
  intro h
  have e := first_step d hs .b hw
  rw [h,first_step d hs .c hw] at e
  have hw1 := (merge d hw).mp e.symm
  have hw2 := (meet_second d hs hw).mp (((meet_first d hs hw).mpr hw1).trans h)
  rw [hw1] at hw2
  norm_num at hw2

include d hs in
theorem same_level (i k : Label) (hw : w ∈ rectangle) :
    block j g G H s i w = block j g G H s k w ↔ Same i k w := by
  cases i <;> cases k <;>
    simp [Same,meet_first d hs hw,meet_second d hs hw,disjoint d hs hw] <;>
    rw [eq_comm] <;> simp [meet_first d hs hw,meet_second d hs hw,disjoint d hs hw]

end LeanLibrary.AlignedReturn
