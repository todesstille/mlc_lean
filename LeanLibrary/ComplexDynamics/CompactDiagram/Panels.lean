module

public import LeanLibrary.ComplexDynamics.StripSeed.Result

/-! Compact marked panels and their physical preimage sets. -/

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

theorem compact_panel (hs : Sign s) (H : ℝ) (i : Label) : IsCompact (bounded s H i) := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨(closed_cell s i).inter (isClosed_le (height_continuous s) continuous_const),?_⟩
  apply (isBounded_iff_subset_closedBall (0:ℂ)).mpr
  refine ⟨16+|H|,fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hr : |z.re| ≤ 2 := by rw [abs_of_pos (by linarith [hz.1.1.1])];exact hz.1.1.2
  have ht : |z.im| ≤ 14+|H| := by
    rw [← CylinderEnd.height hs,abs_le]
    constructor <;> linarith [hz.1.2.1,hz.2,le_abs_self H,abs_nonneg H]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

def points (s : ℂ) (H : ℝ) (P : Label → ℂ → ℂ) :=
  P .a '' bounded s H .a ∪ P .b '' bounded s H .b ∪ P .c '' bounded s H .c

theorem point_mem (hw : w ∈ bounded s H i) : P i w ∈ points s H P := by
  cases i
  · exact Or.inl (Or.inl (mem_image_of_mem _ hw))
  · exact Or.inl (Or.inr (mem_image_of_mem _ hw))
  · exact Or.inr (mem_image_of_mem _ hw)

theorem point_cases (hz : z ∈ points s H P) : ∃ i w, w ∈ bounded s H i ∧ P i w = z := by
  rcases hz with (h|h)|h
  · exact ⟨.a,h⟩
  · exact ⟨.b,h⟩
  · exact ⟨.c,h⟩

theorem compact_points (hs : Sign s) (h : ∀ i, ContinuousOn (P i) (bounded s H i)) :
    IsCompact (points s H P) :=
  ((IsCompact.union ((compact_panel hs H .a).image_of_continuousOn (h _))
    ((compact_panel hs H .b).image_of_continuousOn (h _))).union
    ((compact_panel hs H .c).image_of_continuousOn (h _)))

theorem compact_lifts (d : Charts f S A j g G J) (hs : Sign s) (H : ℝ) :
    IsCompact (points s H (lift j g G J s)) ∧ points s H (lift j g G J s) ⊆ X := by
  refine ⟨compact_points hs (fun i => (continuous_lift d hs i).mono fun _ hz => hz.1),?_⟩
  intro z hz
  obtain ⟨i,w,hw,rfl⟩ := point_cases hz
  exact lift_mem d hs hw.1

end LeanLibrary.CompactDiagram
