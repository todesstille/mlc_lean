module

public import LeanLibrary.ComplexDynamics.HighOverlap.All

/-! Persistence of the overlap for every finite return under analytic transport. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighOverlap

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

open LeanLibrary.CompactDiagram LeanLibrary.RepellingFatou
open LeanLibrary.FixedPointSplitting LeanLibrary.QuantitativeInverse
open LeanLibrary.SourceMotion LeanLibrary.AnalyticMotion
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

/-- The extra smallness required only near the cutting height. -/
def SafeOverlap (f : ℂ → ℂ) (s : ℂ) (H : ℝ) (n : ℕ) (P : Label → ℂ → ℂ) : Prop :=
  ∀ w ∈ bounded s H .a, H ≤ s.re*w.im → ∀ k ≤ n, f^[k] (P .a w) ∈ localDisk

theorem overlap (d : Charts f S A j g G J) (hs : Sign s) (hh : 10^13 ≤ H) (n : ℕ) :
    SafeOverlap f s H (depth n) (CompactDiagram.start j g G J s n) :=
  fun _ hw ht _ hk => all_steps d hs hw.1.1 (hh.trans ht) n hk

variable {Z : ℂ → ℂ} {M : ℕ → ℂ → ℂ}

def edge (s : ℂ) (H : ℝ) := {w ∈ bounded s H .a | H ≤ s.re*w.im}

theorem compact_edge (hs : Sign s) (H : ℝ) : IsCompact (edge s H) :=
  (compact_panel hs H .a).inter_right (isClosed_le continuous_const (height_continuous s))

theorem preserve (d : Diagram f S Z s H n P) (ho : SafeOverlap f s H n P)
    (ha : AnalyticOnNhd ℂ f S)
    (hm : ∀ z ∈ SourceMotion.trace f (points s H P) n, Moves M id z) :
    ∀ᶠ l in atTop, ∀ w ∈ bounded s H .a, H ≤ s.re*w.im →
      ∀ k ≤ n, M l (f^[k] (P .a w)) ∈ localDisk := by
  let L := P .a '' edge s H
  have hc : IsCompact L := (compact_edge d.sign H).image_of_continuousOn
    ((d.continuous .a).mono fun _ hz => hz.1)
  have he : L ⊆ points s H P := by
    rintro _ ⟨w,hw,rfl⟩
    exact CompactDiagram.point_mem hw.1
  have ht (k : ℕ) (hk : k ≤ n) : ContinuousOn (f^[k]) L := by
    induction k with
    | zero => exact continuousOn_id
    | succ k ih =>
      rw [iterate_succ']
      exact ha.continuousOn.comp (ih (by omega))
        (fun _ hz => d.valid.path _ (he hz) _ (by omega))
  have hs : IsCompact (SourceMotion.trace f L n) :=
    (finite_Iic n).isCompact_biUnion (fun k hk => hc.image_of_continuousOn (ht k hk))
  have hu : ∀ z ∈ SourceMotion.trace f L n, ∀ᶠ p in along z, M p.1 p.2 ∈ localDisk := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    obtain ⟨hl,⟨_,⟨w,hw,rfl⟩,rfl⟩⟩ := mem_iUnion.mp hk
    exact (hm _ (included (CompactDiagram.point_mem hw.1) hl)).maps
      (isOpen_ball.mem_nhds (ho w hw.1 hw.2 k hl))
  filter_upwards [compact hs (P := fun l z => M l z ∈ localDisk) hu] with l hl w hw hh k hk
  exact hl _ (included (show P .a w ∈ L from ⟨w,⟨hw,hh⟩,rfl⟩) hk)

end LeanLibrary.HighOverlap
