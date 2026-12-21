module

public import LeanLibrary.ComplexDynamics.CriticalEdge.Match

/-! The critical seam on all four closed blocks and the unbounded tails. -/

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

theorem right_edge (hw : w ∈ rectangle) (hx : w.re = 1) : w+1 ∈ rectangle := by
  refine ⟨?_,?_,?_⟩
  · rw [add_re,one_re];linarith
  · rw [add_re,one_re];linarith
  · rw [add_im,one_im,add_zero];exact hw.2.2

variable (d : Charts f S A j g G H)

include d in
theorem side_seam (hw : w ∈ target) (s : ℂ) :
    SheetVertex.side j G s (w+1) = SheetVertex.side j id s w := by
  have he : G (physical j (w+1)) = physical j w := d.toData.seam hw
  rw [SheetVertex.side,SheetVertex.line,he]
  rfl

include d in
theorem tile_high (ho : outer w) (hs : Sign s) (h : 0 < s.re*w.im) :
    tile j g G s (w+1) = CriticalPair.up (G (physical j w)) := by
  have hn : w+1 ≠ 2 := by intro he;apply ho.nonzero;linear_combination he
  rw [tile,comp_apply,SheetVertex.next,ite_eq_right hn,side_seam d ho.1,
    match_principal d ho hs h]

include d in
theorem tile_low (hw : w ∈ rectangle) (ho : outer w) (hs : Sign s) (h : s.re*w.im < 0) :
    tile j g G s (w+1) = CriticalPair.up (H (physical j w)) := by
  have hn : w+1 ≠ 2 := by intro he;apply ho.nonzero;linear_combination he
  rw [tile,comp_apply,SheetVertex.next,ite_eq_right hn,side_seam d ho.1,
    match_companion d hw ho hs h]

include d in
theorem vertex (s : ℂ) :
    tile j g G s (1+1) = CriticalPair.up (G (physical j 1)) ∧
    tile j g G s (1+1) = CriticalPair.up (H (physical j 1)) := by
  rw [one_add_one_eq_two,tile_vertex,d.physical_map.marked,
    (d.inverse.coalesce _ mark_mem).mpr rfl]
  exact ⟨rfl,rfl⟩

include d in
theorem along_edge (hw : w ∈ rectangle) (hx : w.re = 1) (hs : Sign s) :
    (tile j g G s (w+1) = CriticalPair.up (G (physical j w)) ↔ 0 ≤ s.re*w.im) ∧
    (tile j g G s (w+1) = CriticalPair.up (H (physical j w)) ↔ s.re*w.im ≤ 0) := by
  by_cases hn : w.im = 0
  · have he : w = 1 := Complex.ext (by rw [hx,one_re]) (by rw [hn,one_im])
    subst w
    simp only [one_im,mul_zero,le_refl,iff_true]
    exact vertex d s
  have ho := seam_outer hx hn
  have he : CriticalPair.up (H (physical j w)) ≠ CriticalPair.up (G (physical j w)) := by
    intro ht
    have hh := congrArg (fun z : ℂ => z^2) ht
    simp only [up_sq] at hh
    have hv := (d.inverse.coalesce _ (d.toData.band hw)).mp hh
    rw [← d.physical_map.marked] at hv
    exact ho.nonzero (d.physical_map.injective hw.1 AttractingSector.one_mem hv)
  have hr : s.re ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  rcases lt_or_gt_of_ne (mul_ne_zero hr hn) with h | h
  · rw [tile_low d hw ho hs h]
    simp [he,h.le,h.not_ge]
  · rw [tile_high d ho hs h]
    simp [Ne.symm he,h.le,h.not_ge]

include d in
theorem unbounded_edge (ho : outer w) (hs : Sign s) (h : 0 < s.re*w.im) :
    SheetVertex.side j id s w ∈ X ∧
    g (SheetVertex.side j id s w) = SheetVertex.side j G s w := by
  have hm := on_sheet d ho hs h
  have hh := side_safe d ho.1 hs
  have he := match_principal d ho hs h
  have hp : 0 < (CriticalPair.up (physical j w)).im := by
    have hz := safe_slit (safe_sector (d.toData.image ho.1))
    apply up_pos
    rw [mem_slitPlane_iff,neg_re,neg_im]
    by_cases hn : (physical j w).im = 0
    · left;by_contra! h
      exact real_misses (by linarith : 0 ≤ (physical j w).re) hn hz
    exact Or.inr (neg_ne_zero.mpr hn)
  refine ⟨hm,?_⟩
  change _ = s * CriticalPair.up (G (physical j w))
  rw [← he]
  rcases hs with rfl|rfl
  · rw [one_mul,upper_step d.inverse.branch hm hh
      (by rw [SheetVertex.side,one_mul];exact hp)]
  · rw [neg_one_mul,lower_step d.inverse.branch hm hh
      (by rw [SheetVertex.side,neg_one_mul,neg_im];exact neg_neg_of_pos hp),neg_neg]

end LeanLibrary.CriticalEdge
