module

public import LeanLibrary.ComplexDynamics.CubicLog.Result

/-! The noncompact main panel, on both orientations. -/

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

/-- The main panel enters the chosen infinite end. The other two stay compact. -/
def cell (s : ℂ) (i : Label) := {w : ℂ | w ∈ CubicLog.strip ∧
    -13 ≤ s.re*w.im ∧ (s.re*w.im ≤ 13 ∨ i = .a)}

theorem height (hs : Sign s) (w : ℂ) : |s.re*w.im| = |w.im| := by
  rcases hs with rfl|rfl <;> simp

theorem lower (hs : Sign s) (hw : w ∈ rectangle) (i : Label) : w ∈ cell s i := by
  have hh := hw.2.2
  rw [← height hs,abs_le] at hh
  exact ⟨in_strip hw,hh.1,Or.inl hh.2⟩

theorem high {i : Label} (hs : Sign s) (hw : w ∈ cell s i) (hn : w ∉ rectangle) :
    13 < s.re*w.im ∧ i = .a := by
  have h : 13 < s.re*w.im := by
    by_contra! h
    exact hn ⟨hw.1.1,hw.1.2,by rw [← height hs,abs_le];exact ⟨hw.2.1,h⟩⟩
  exact ⟨h,hw.2.2.resolve_left h.not_ge⟩

theorem far (hs : Sign s) (hw : w ∈ CubicLog.strip) (hh : 2 < s.re*w.im) : outer w := by
  refine ⟨hw.1,?_⟩
  rw [← height hs,abs_of_pos (by linarith : 0 < s.re*w.im)]
  linarith [hw.2]

theorem same_band (hw : w ∈ CubicLog.strip) (hv : v ∈ CubicLog.strip) (he : v.im = w.im) :
    v ∈ rectangle ↔ w ∈ rectangle := by
  exact ⟨fun h => ⟨hw.1,hw.2,he ▸ h.2.2⟩,fun h => ⟨hv.1,hv.2,by rw [he];exact h.2.2⟩⟩

def entry (j g : ℂ → ℂ) (s w : ℂ) := g (g (SheetVertex.side j id s w))

open scoped Classical

def lift (j g G H : ℂ → ℂ) (s : ℂ) (i : Label) (w : ℂ) :=
  if w ∈ rectangle then block j g G H s i w else entry j g s w

theorem low_lift (hw : w ∈ rectangle) (i : Label) :
    lift j g G H s i w = block j g G H s i w := by rw [lift,ite_eq_left hw]

variable (d : Charts f S A j g G H) (hs : Sign s)

include d hs in
theorem enter (hw : w ∈ CubicLog.strip) (hh : 2 < s.re*w.im) :
    SheetVertex.side j id s w ∈ X ∧
    g (SheetVertex.side j id s w) = SheetVertex.side j G s w :=
  unbounded_edge d (far hs hw hh) hs (by linarith)

include d hs in
theorem high_lift (hw : w ∈ CubicLog.strip) (hh : 2 < s.re*w.im) :
    lift j g G H s .a w = entry j g s w := by
  by_cases hn : w ∈ rectangle
  · have hm : w ≠ 2 := by intro h;rw [h] at hh;norm_num at hh
    rw [low_lift hn,main_step d hs hn hm,entry,(enter d hs hw hh).2]
  rw [lift,ite_eq_right hn]

include d hs in
theorem entry_add (hw : w ∈ CubicLog.strip) (hv : w+1 ∈ CubicLog.strip) (hh : 2 < s.re*w.im) :
    entry j g s w = g (entry j g s (w+1)) := by
  have hh' : 2 < s.re*(w+1).im := by simpa using hh
  rw [entry,entry,(enter d hs hv hh').2,side_seam d hw.1]

end LeanLibrary.CylinderEnd
