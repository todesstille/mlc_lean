module

public import LeanLibrary.ComplexDynamics.HighOverlap.Result

/-! Moving a parabolic diagram by a single change of coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingDiagram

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

open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.CompactDiagram LeanLibrary.RepellingFatou
open LeanLibrary.FixedPointSplitting LeanLibrary.QuantitativeInverse
open LeanLibrary.SourceMotion LeanLibrary.AnalyticMotion
variable {Z : ℂ → ℂ} {M F U : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ} {B : ℕ → ℝ}
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

/-- Physical statements before the re-entry in the right-hand Fatou chart. -/
structure Sections (f : ℂ → ℂ) (S : Set ℂ) (Z : ℂ → ℂ) (s : ℂ)
    (H : ℝ) (n : ℕ) (P : Label → ℂ → ℂ) : Prop where
  continuous : ∀ i, ContinuousOn (P i) (bounded s H i)
  analytic : ∀ i w, w ∈ bounded s H i → w ≠ 1 → w ≠ 2 → AnalyticWithinAt ℂ (P i) (bounded s H i) w
  same : ∀ i k w, w ∈ bounded s H i → w ∈ bounded s H k → (P i w = P k w ↔ Same i k w)
  across : ∀ i k w, w ∈ bounded s H i → w+1 ∈ bounded s H k →
    (f (P i w) = P k (w+1) ↔ Across s i k w)
  path : ∀ i w, w ∈ bounded s H i → Travel f S n (P i w) (Z w)
  overlap : SafeOverlap f s H n P

theorem transfer (d : Diagram f S Z s H n P) (h : SafeOverlap f s H n P)
    (a : StripSeed.Incoming f S Z F U B) (b : Family f S criticalValue F M T)
    (hf : ∀ᶠ l in atTop, F l 0 = 0)
    (hu : ∀ᶠ l in atTop, ∀ w ∈ CubicLog.strip, U l w ≠ 0) :
    ∃ C : ℕ → ℂ → ℂ, (∀ z ∈ points s H P, Moves C id z) ∧
      ∀ᶠ l in atTop, Sections (F l) (T l) (U l) s H n (fun i => C l ∘ P i) := by
  let C := SourceMotion.step f M (StripSeed.seed f Z M U) n
  obtain ⟨hm,hc⟩ := StripSeed.motion a b d.valid
  have ha (i : Label) := StripSeed.agrees a b (compact_panel d.sign H i)
    (fun _ hw => hw.1.1.1)
  have he : ∀ᶠ l in atTop, ∀ i w, w ∈ bounded s H i → StripSeed.seed f Z M U l (Z w) = U l w := by
    filter_upwards [ha .a,ha .b,ha .c] with l ha hb hc i
    cases i
    · exact ha
    · exact hb
    · exact hc
  refine ⟨C,fun z hz => hm z (included hz (Nat.zero_le _)),?_⟩
  filter_upwards [hc,he,hf,hu,HighOverlap.preserve d h b.analytic hm]
    with l hl he hf hu hs
  have hy {i : Label} {w : ℂ} (hw : w ∈ bounded s H i) :
      AnalyticAt ℂ (C l) (P i w) := hl.analytic _ (included (CompactDiagram.point_mem hw) (Nat.zero_le _))
  constructor
  · intro i w hw
    exact (hy hw).continuousAt.comp_continuousWithinAt (f := P i) (d.continuous i w hw)
  · intro i w hw h₁ h₂
    exact (hy hw).comp_analyticWithinAt (f := P i) (d.analytic _ _ hw h₁ h₂)
  · intro i j w hw hv
    exact (hl.contacts (CompactDiagram.point_mem hw) (CompactDiagram.point_mem hv)
      d.depth_pos).1.trans (d.same _ _ _ hw hv)
  · intro i j w hw hv
    exact (hl.contacts (CompactDiagram.point_mem hw) (CompactDiagram.point_mem hv)
      d.depth_pos).2.trans (d.across _ _ _ hw hv)
  · intro i w hw
    have H₁ : StripSeed.seed f Z M U l (f^[n] (P i w)) = U l w := by
      rw [(d.path i w hw).endpoint,he i w hw]
    rw [← H₁]
    exact hl.path (CompactDiagram.point_mem hw) hf (by rw [H₁];exact hu _ hw.1.1)
  intro w hw hh k hk
  change (F l)^[k] (C l _) ∈ localDisk
  rw [hl.iterate_eq (CompactDiagram.point_mem hw) hk]
  exact hs w hw hh k hk

end LeanLibrary.MovingDiagram
