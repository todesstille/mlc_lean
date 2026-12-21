module

public import LeanLibrary.ComplexDynamics.CompactDiagram.Deep

/-! Precise physical contacts of the three preimage panels. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactDiagram

open LeanLibrary.ParabolicReturn LeanLibrary.PerturbedAtlas

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

variable (d : Charts f S A j g G J) (hs : Sign s)

include d hs in
theorem same (hw : w ∈ cell s i) (hv : w ∈ cell s k) :
    lift j g G J s i w = lift j g G J s k w ↔ Same i k w := by
  have he := full_shifts d hs hw hv
  constructor
  · intro h
    rcases he.mp ⟨0,h⟩ with hh|hh
    · exact hh.2
    exact False.elim (by simpa using hh.1)
  intro h
  obtain ⟨m,hm⟩ := he.mpr (Or.inl ⟨rfl,h⟩)
  have ht := shift_time d hs hw hv m hm
  have h₀ : m = 0 := by simpa using ht
  subst m;exact hm

include d hs in
theorem next (hw : w ∈ cell s i) (hv : w+1 ∈ cell s k) :
    lift j g G J s i w = g (lift j g G J s k (w+1)) ↔ Across s i k w := by
  have he := full_shifts d hs hw hv
  constructor
  · intro h
    rcases he.mp ⟨1,h⟩ with hh|hh
    · exact False.elim (by simpa using hh.1)
    exact hh.2
  intro h
  obtain ⟨m,hm⟩ := he.mpr (Or.inr ⟨rfl,h⟩)
  have ht := shift_time d hs hw hv m hm
  have h₁ : m = 1 := by exact_mod_cast (add_left_cancel ht).symm
  subst m;exact hm

include d hs in
theorem contact (hw : w ∈ cell s i) (hv : w+1 ∈ cell s k)
    (hu : 0 < (g^[n] (lift j g G J s i w)).re)
    (ht : 0 < (g^[n+1] (lift j g G J s k (w+1))).re) :
    f (start j g G J s n i w) = start j g G J s n k (w+1) ↔ Across s i k w := by
  have hg := d.inverse.branch
  have hx := lift_mem d hs hw
  have hy := lift_mem d hs hv
  unfold start
  rw [iterate_succ_apply' g n (lift j g G J s i w),hg.equation _ (hg.maps.iterate n hx),
    square_inj hu ht,iterate_succ_apply,(hg.inj.iterate hg.maps n).eq_iff hx (hg.maps hy)]
  exact next d hs hw hv

include d hs in
theorem level (hw : w ∈ cell s i) (hv : w ∈ cell s k)
    (hu : 0 < (g^[n+1] (lift j g G J s i w)).re)
    (ht : 0 < (g^[n+1] (lift j g G J s k w)).re) :
    start j g G J s n i w = start j g G J s n k w ↔ Same i k w := by
  have hg := d.inverse.branch
  rw [start,start,square_inj hu ht,(hg.inj.iterate hg.maps (n+1)).eq_iff
    (lift_mem d hs hw) (lift_mem d hs hv)]
  exact same d hs hw hv

end LeanLibrary.CompactDiagram
