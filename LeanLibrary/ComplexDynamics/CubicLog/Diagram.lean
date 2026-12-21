module

public import LeanLibrary.ComplexDynamics.CubicLog.Vertices

/-! The entire closed strip models the same relation as the compact physical diagram. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicLog

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

open LeanLibrary.LogarithmicRotation
open scoped Real

def panel (s : ℂ) (i : Label) (w : ℂ) := value s i (mark s w)

theorem panel_model (hs : Sign s) (i : Label) (hw : w ∈ strip) :
    model (panel s i w) = mark s w ^ 2 := value_model hs i (mark_mem hs hw)

theorem at_level (hs : Sign s) (hw : w ∈ strip) (i k : Label) :
    panel s i w = panel s k w ↔ Same i k w := by
  have ha : mark s w ^ 2 = criticalValue ∧ s.re*(mark s w).im < 0 ↔ w = 1 := by
    rw [vertices hs hw]
    constructor
    · rintro ⟨h,h'⟩
      rcases h with h|rfl
      · exact h
      · exact False.elim ((right hs (by norm_num : (2:ℂ).re = 2)).2.not_gt h')
    · rintro rfl;exact ⟨Or.inl rfl,(left hs one_re).2⟩
  have hb : mark s w ^ 2 = criticalValue ∧ 0 < s.re*(mark s w).im ↔ w = 2 := by
    rw [vertices hs hw]
    constructor
    · rintro ⟨rfl|h,h'⟩
      · exact False.elim ((left hs one_re).2.not_gt h')
      · exact h
    · rintro rfl;exact ⟨Or.inr rfl,(right hs (by norm_num)).2⟩
  rw [panel,panel,CubicClosure.same hs (mark_mem hs hw) (mark_ne hs w),ha,hb,Same]

theorem on_edge (hs : Sign s) (hx : w.re = 1) (i k : Label)
    (hi : 1 + panel s i w ∈ slitPlane) (hk : 1 + panel s k (w+1) ∈ slitPlane) :
    panel s i w = panel s k (w+1) ↔ Across s i k w := by
  rw [panel,change_side hs] at hk
  obtain ⟨hr,hh⟩ := left hs hx
  rw [panel,panel,change_side hs,boundary_pairs hs hr hh i k hi hk,Pairing,
    (left_threshold hs hx).1,(left_threshold hs hx).2,Across]

theorem edge_re (hw : w ∈ strip) (hv : w+1 ∈ strip) : w.re = 1 := by
  have he := hv.2
  rw [add_re,one_re] at he
  linarith [hw.1]

theorem across_symm (hs : Sign s) (hw : w ∈ strip) (hv : v ∈ strip) (i k : Label)
    (hi : 1 + panel s i w ∈ slitPlane) (hk : 1 + panel s k v ∈ slitPlane) :
    panel s i w = panel s k v ↔ Identified s i w k v := by
  constructor
  · intro h
    have e := congrArg model h
    rw [panel_model hs _ hw,panel_model hs _ hv,on_strip hs hw hv] at e
    rcases e with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,(at_level hs hw i k).mp h⟩
    · exact Or.inr (Or.inl ⟨rfl,(on_edge hs (edge_re hw hv) i k hi hk).mp h⟩)
    · exact Or.inr (Or.inr ⟨rfl,(on_edge hs (edge_re hv hw) k i hk hi).mp h.symm⟩)
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (at_level hs hw i k).mpr h
    · exact (on_edge hs (edge_re hw hv) i k hi hk).mpr h
    · exact ((on_edge hs (edge_re hv hw) k i hk hi).mpr h).symm

end LeanLibrary.CubicLog
