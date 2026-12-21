module

public import LeanLibrary.ComplexDynamics.CubicLog.Diagram

/-! Exact equivalence of the two compact diagrams. -/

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

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}

theorem panel_continuous (hs : Sign s) (i : Label) : ContinuousOn (panel s i) strip :=
  ((pick_continuous s i).comp
    (fun w _ => (mark_analytic s w).continuousAt.continuousWithinAt)
    (fun _ hw => mark_mem hs hw)).pow 2

theorem panel_analytic (hs : Sign s) (i : Label) (hw : 1 < w.re) (hv : w.re < 2) :
    AnalyticAt ℂ (panel s i) w :=
  ((pick_analytic s i (mark_pos hs hw hv)).comp (mark_analytic s w)).pow 2

theorem in_strip (hw : w ∈ rectangle) : w ∈ strip := ⟨hw.1,hw.2.1⟩

/-- Equality in the polynomial chart is precisely equality in the
repelling cylinder, provided both model points are off the deleted ray. -/
theorem diagrams (d : Charts f S A j g G H) (hs : Sign s) (hr : Repelling f g Ψ)
    (hw : w ∈ rectangle) (hv : v ∈ rectangle) (i k : Label)
    (hi : 1 + panel s i w ∈ slitPlane) (hk : 1 + panel s k v ∈ slitPlane) :
    imageBlock j g G H Ψ s i w = imageBlock j g G H Ψ s k v ↔ panel s i w = panel s k v :=
  (identified_iff d hs hr i k hw hv).trans
    (across_symm hs (in_strip hw) (in_strip hv) i k hi hk).symm

end LeanLibrary.CubicLog
