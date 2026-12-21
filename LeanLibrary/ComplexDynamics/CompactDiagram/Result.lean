module

public import LeanLibrary.ComplexDynamics.CompactDiagram.Contacts

/-! One compact marked diagram, including all intermediate physical points. -/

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

structure Diagram (f : ℂ → ℂ) (S : Set ℂ) (Z : ℂ → ℂ) (s : ℂ)
    (H : ℝ) (l : ℕ) (P : Label → ℂ → ℂ) : Prop where
  sign : Sign s
  depth_pos : 1 ≤ l
  continuous : ∀ i, ContinuousOn (P i) (bounded s H i)
  analytic : ∀ i w, w ∈ bounded s H i → w ≠ 1 → w ≠ 2 → AnalyticWithinAt ℂ (P i) (bounded s H i) w
  same : ∀ i k w, w ∈ bounded s H i → w ∈ bounded s H k → (P i w = P k w ↔ Same i k w)
  across : ∀ i k w, w ∈ bounded s H i → w+1 ∈ bounded s H k →
    (f (P i w) = P k (w+1) ↔ Across s i k w)
  path : ∀ i w, w ∈ bounded s H i → Travel f S l (P i w) (Z w)
  location : ∀ z ∈ points s H P, deep f l z

theorem diagrams (d : Charts f S A j g G J) (hs : Sign s) (H : ℝ) :
    ∀ᶠ n in atTop, Diagram f S (physical j) s H (depth n) (start j g G J s n) := by
  obtain ⟨hk,hi⟩ := compact_lifts d hs H
  filter_upwards [signs hk hi] with n hn
  have hh {i : Label} {w : ℂ} (hw : w ∈ bounded s H i) :=
    hn d.inverse.branch _ (point_mem hw)
  refine ⟨hs,by unfold depth;omega,
    fun i => (start_continuous d hs n i).mono fun _ hz => hz.1,
    fun i _ hw h₁ h₂ => (start_analytic d hs n i hw.1 h₁ h₂).mono fun _ hz => hz.1,
    fun _ _ _ hw hv => level d hs hw.1 hv.1 (hh hw).2.1 (hh hv).2.1,
    fun _ _ _ hw hv => contact d hs hw.1 hv.1 (hh hw).1 (hh hv).2.1,
    fun _ _ hw => travel d hs hw.1 (n+1),?_⟩
  intro z hz
  obtain ⟨i,w,hw,rfl⟩ := point_cases hz
  exact (hh hw).2.2

theorem Diagram.valid {Z : ℂ → ℂ} (d : Diagram f S Z s H n P) :
    SourceMotion.Valid f S (Z '' target) (points s H P) n := by
  refine ⟨compact_points d.sign d.continuous,?_,?_⟩
  · intro z hz k hk
    obtain ⟨i,w,hw,rfl⟩ := point_cases hz
    exact ((d.path i w hw).path k hk).1
  intro z hz
  obtain ⟨i,w,hw,rfl⟩ := point_cases hz
  exact ⟨w,hw.1.1.1,(d.path _ _ hw).endpoint.symm⟩

end LeanLibrary.CompactDiagram
