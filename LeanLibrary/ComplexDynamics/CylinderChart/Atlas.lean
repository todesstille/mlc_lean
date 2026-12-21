module

public import LeanLibrary.ComplexDynamics.AnalyticSelection.Result

/-! The unnormalized chart on the punctured model collar. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

def punctured := collar \ {0}

theorem punctured_open : IsOpen punctured := collar_open.sdiff isClosed_singleton

/-- Conditions for descending the return maps through the cubic model. -/
structure Atlas (s : ℂ) (Q : Label → ℂ → ℂ) : Prop where
  sign : Sign s
  nonzero : ∀ i w, w ∈ cell s i → Q i w ≠ 0
  continuous : ∀ i, ContinuousOn (Q i) (cell s i)
  regular : ∀ i w, w ∈ cell s i → w ≠ 1 → w ≠ 2 → AnalyticWithinAt ℂ (Q i) (cell s i) w
  equivalent : ∀ i k w v, w ∈ cell s i → v ∈ cell s k →
    panel s i w ∈ collar → panel s k v ∈ collar →
    (Q i w = Q k v ↔ panel s i w = panel s k v)

variable {Q : Label → ℂ → ℂ}

/-- Outside the represented domain we use a dummy value. -/
def descend (s : ℂ) (Q : Label → ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ t : Label × ℂ, t.2 ∈ cell s t.1 ∧ panel s t.1 t.2 = z
    then Q h.choose.1 h.choose.2 else 0

theorem panel_ne (hs : Sign s) {i : Label} (hw : w ∈ cell s i) : panel s i w ≠ 0 := by
  intro h
  have he := panel_model hs i hw.1
  rw [h,show model 0 = 0 by simp [model]] at he
  exact (pow_ne_zero 2 (mark_ne hs w)) he.symm

theorem Atlas.represent (h : Atlas s Q) {i : Label} (hw : w ∈ cell s i)
    (hz : z ∈ collar) (he : panel s i w = z) : descend s Q z = Q i w := by
  have hp : ∃ t : Label × ℂ, t.2 ∈ cell s t.1 ∧ panel s t.1 t.2 = z :=
    ⟨(i,w),hw,he⟩
  rw [descend,dite_eq_left hp]
  exact (h.equivalent _ _ _ _ hp.choose_spec.1 hw (by rw [hp.choose_spec.2];exact hz)
    (by rw [he];exact hz)).mpr (hp.choose_spec.2.trans he.symm)

theorem Atlas.ne (h : Atlas s Q) (hz : z ∈ punctured) : descend s Q z ≠ 0 := by
  obtain ⟨i,w,hw,he⟩ := ModelCollar.covered h.sign hz.1 hz.2
  rw [h.represent hw hz.1 he]
  exact h.nonzero i w hw

theorem Atlas.inj (h : Atlas s Q) : InjOn (descend s Q) punctured := by
  intro x hx y hy he
  obtain ⟨i,w,hw,hx'⟩ := ModelCollar.covered h.sign hx.1 hx.2
  obtain ⟨k,v,hv,hy'⟩ := ModelCollar.covered h.sign hy.1 hy.2
  rw [h.represent hw hx.1 hx',h.represent hv hy.1 hy'] at he
  rw [← hx',← hy']
  exact (h.equivalent _ _ _ _ hw hv (by rw [hx'];exact hx.1)
    (by rw [hy'];exact hy.1)).mp he

end LeanLibrary.CylinderChart
