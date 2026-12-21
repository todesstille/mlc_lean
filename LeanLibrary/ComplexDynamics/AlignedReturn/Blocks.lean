module

public import LeanLibrary.ComplexDynamics.CriticalEdge.Result

/-! Three physical inverse blocks with a common return time of two for either orientation. -/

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

/-- The principal inverse, its companion, and the companion of the next inverse. -/
inductive Label
  | a
  | b
  | c
  deriving DecidableEq

/-- All three blocks have the same physical time. The middle label
takes one extra global step, which does not change its cylinder class. -/
def block (j g G H : ℂ → ℂ) (s : ℂ) : Label → ℂ → ℂ
  | .a, w => s * tile j g G s w
  | .b, w => g (SheetVertex.side j H s w)
  | .c, w => s * tile j g G (-s) w

theorem flip (hs : Sign s) : Sign (-s) := by
  rcases hs with rfl|rfl <;> simp [Sign]

theorem sign_ne (hs : Sign s) : s ≠ 0 := by
  rcases hs with rfl|rfl <;> norm_num

theorem sign_sq (hs : Sign s) (x : ℂ) : (s*x)^2 = x^2 := by
  rcases hs with rfl|rfl <;> simp

theorem sign_double (hs : Sign s) (hx : double x) : s * CriticalPair.up x ∈ X := by
  rcases hs with rfl|rfl
  · rw [one_mul];exact hx.1
  · rw [neg_one_mul];exact hx.2

variable (d : Charts f S A j g G H) (hs : Sign s)

include d hs in
theorem companion_in (hw : w ∈ rectangle) : SheetVertex.side j H s w ∈ X :=
  sign_double hs (d.toData.companion hw)

include d hs in
theorem block_in (i : Label) (hw : w ∈ rectangle) : block j g G H s i w ∈ X := by
  cases i with
  | a => exact sign_double hs (d.pulled hs hw).2
  | b => exact d.inverse.branch.maps (companion_in d hs hw)
  | c => exact sign_double hs (d.pulled (flip hs) hw).2

include d hs in
theorem first_step (i : Label) (hw : w ∈ rectangle) :
    f (block j g G H s i w ^ 2) =
      if i = .b then H (physical j w) else G (physical j w) := by
  cases i with
  | a => rw [block,sign_sq hs,d.tile_equation hs hw];rfl
  | b => rw [block,d.inverse.branch.equation _ (companion_in d hs hw),side_sq hs];rfl
  | c => rw [block,sign_sq hs,d.tile_equation (flip hs) hw];rfl

include d hs in
theorem two_steps (i : Label) (hw : w ∈ rectangle) :
    f (f (block j g G H s i w ^ 2)) = physical j w := by
  rw [first_step d hs i hw]
  split
  · exact (d.inverse.right _ (d.toData.band hw)).equation
  · exact (d.inverse.left _ (d.toData.band hw)).equation

end LeanLibrary.AlignedReturn
