module

public import LeanLibrary.ComplexDynamics.CriticalEdge.Outside

/-! Exact matching of physical inverse branches on both vertical edges. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalEdge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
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

open LeanLibrary.SheetVertex (side line)

theorem side_project (hs : Sign s) (j G : ℂ → ℂ) (w : ℂ) :
    project (SheetVertex.side j G s w) = -4/SheetVertex.line j G w := by
  rw [project,side_sq hs]

variable (d : Charts f S A j g G H)

include d in
theorem on_sheet (hw : outer w) (hs : Sign s) (h : 0 < s.re*w.im) :
    SheetVertex.side j id s w ∈ X := by
  have he : project (SheetVertex.side j id s w) = j w :=
    (side_project hs _ _ _).trans (unproject j w)
  have hp := lift_sign d hw hs h
  rw [X,mem_ofPred,he]
  refine ⟨?_,?_,(outside d hw).1,Or.inl hp⟩
  · intro hn;simp [hn] at hp
  · linarith [sector_norm (d.chart.maps hw.1)]

include d in
theorem side_safe (hw : w ∈ target) (hs : Sign s) :
    safe (project (SheetVertex.side j id s w)) := by
  rw [side_project hs]
  exact safe_sector (d.toData.image hw)

include d in
theorem match_principal (hw : outer w) (hs : Sign s) (h : 0 < s.re*w.im) :
    g (SheetVertex.side j id s w) ^ 2 = G (physical j w) := by
  have hu := on_sheet d hw hs h
  have hn := imaginary_ne (safe_slit (side_safe d hw.1 hs))
  have he : SheetVertex.side j id s w ^ 2 = physical j w := side_sq hs _ _ _
  have hx : physical j w ≠ criticalValue := by
    rw [← d.physical_map.marked]
    exact d.physical_map.injective.ne hw.1 AttractingSector.one_mem hw.nonzero
  have hv := (d.toData.image hw.1).window hx
  exact (primary_choice d.inverse.branch d.inverse.first.toPrincipal hu
    (lift_sign d hw hs h) hn (by rwa [he])).trans (congrArg G he)

include d in
theorem match_companion (hw : w ∈ rectangle) (ho : outer w) (hs : Sign s)
    (h : s.re*w.im < 0) : g (SheetVertex.side j id s w) ^ 2 = H (physical j w) := by
  have hs' : Sign (-s) := by rcases hs with rfl|rfl <;> simp [Sign]
  have hu := on_sheet d ho hs' (by rw [neg_re,neg_mul];linarith)
  have he : SheetVertex.side j id (-s) w = -SheetVertex.side j id s w := neg_mul _ _
  rw [he] at hu
  have hi := d.toData.band hw
  have hx := side_safe d hw.1 hs
  have ht := side_project hs j id w
  have hv : SheetVertex.side j id s w ∈ X := by
    have hh := d.strip.bounded _ hw.1 hw.2.1 hw.2.2
    have hn := norm_le_norm_sub_add (j w) 27
    rw [norm_ofNat] at hn
    rw [X,mem_ofPred]
    refine ⟨fun h => hu.1 (by rw [h,neg_zero]),?_,?_,Or.inr ⟨imaginary_ne (safe_slit hx),?_⟩⟩
    · linarith [hx.1]
    · rw [ht];exact (unproject j w).symm ▸ (outside d ho).1
    · rw [ht,SheetVertex.line,id_eq,unproject];linarith
  have hp := match_principal d ho hs' (by rw [neg_re,neg_mul];linarith)
  rw [he] at hp
  have hk : SheetVertex.side j id s w ^ 2 = physical j w := side_sq hs _ _ _
  have ha := d.inverse.compatible _ hv (by rwa [hk])
  rw [hk] at ha
  exact ha.resolve_left fun hl => opposite d.inverse.branch hv hu (hl.trans hp.symm)

end LeanLibrary.CriticalEdge
