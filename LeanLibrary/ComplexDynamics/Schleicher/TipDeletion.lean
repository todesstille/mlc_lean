module

public import LeanLibrary.ComplexDynamics.Schleicher.RealizedTips

/-! Topological detection of the attachment set by deleting points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.Tuning.Root

variable {x y r : ℂ} {M : Set ℂ}
variable {P : Root} {a d : ℂ}
variable {K E : Set ℂ}
variable {S : Set ℂ} {p : ℝ}
variable {A : ℂ → ℂ}

/-- Every exterior point can be joined to a point of the copy by a
continuum avoiding all of the copy except that one attachment. -/
theorem exterior_bridge (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    ∃ K ⊆ mandelbrotSet, IsConnected K ∧ IsCompact K ∧ x ∈ K ∧
      ∃ r ∈ tunedTips P, K ∩ P.locus = {r} := by
  obtain ⟨r,hr,he,_⟩ := exterior_fiber_contact P hx hn
  let K := connectedComponentIn (mandelbrotSet \ P.locus) x
  have hi : K ⊆ mandelbrotSet := (connectedComponentIn_subset _ _).trans sdiff_subset
  have ht := closure_minimal hi isClosed_mandelbrotSet
  have hh : x ∈ closure K := subset_closure (mem_connectedComponentIn ⟨hx,hn⟩)
  exact ⟨closure K,ht,⟨⟨_,hh⟩,isPreconnected_connectedComponentIn.closure⟩,
    isCompact_mandelbrotSet.of_isClosed_subset isClosed_closure ht,hh,_,hr,he⟩

theorem connected_off_copy_subset (he : E ⊆ P.locus) (hc : IsConnected (P.locus \ E))
    (hd : Disjoint E (tunedTips P)) : IsConnected (mandelbrotSet \ E) := by
  have hi : P.locus \ E ⊆ mandelbrotSet \ E := sdiff_subset_sdiff_left P.locus_subset
  obtain ⟨p,hp⟩ := hc.1
  let S := connectedComponentIn (mandelbrotSet \ E) p
  have hs : P.locus \ E ⊆ S := hc.2.subset_connectedComponentIn hp hi
  suffices hh : mandelbrotSet \ E ⊆ S by
    rw [Subset.antisymm hh (connectedComponentIn_subset _ _)]
    exact ⟨⟨p,hs hp⟩,isPreconnected_connectedComponentIn⟩
  rintro x ⟨hx,hn⟩
  by_cases ho : x ∈ P.locus
  · exact hs ⟨ho,hn⟩
  obtain ⟨K,hk,hc',_,hx',r,hr,he'⟩ := exterior_bridge P hx ho
  have ht := he'.symm.subset (mem_singleton _)
  have hn' : r ∉ E := fun h => disjoint_left.mp hd h hr
  have hf : K ⊆ mandelbrotSet \ E := by
    intro y hy
    refine ⟨hk hy,fun h => ?_⟩
    have e : y = r := he'.subset ⟨hy,he h⟩
    exact hn' (e ▸ h)
  dsimp only [S]
  rw [connectedComponentIn_eq (hs ⟨ht.2,hn'⟩)]
  exact hc'.2.subset_connectedComponentIn ht.1 hf hx'

/-- For any deletions leaving the copy connected and nonempty,
the obstruction to connectedness in M is exactly deletion of a tip. -/
theorem deletion_iff (hp : P ≠ cusp) (he : E ⊆ P.locus) (hc : IsConnected (P.locus \ E)) :
    IsConnected (mandelbrotSet \ E) ↔ Disjoint E (tunedTips P) := by
  refine ⟨?_,connected_off_copy_subset he hc⟩
  intro hm
  refine disjoint_left.mpr ?_
  intro r hr ht
  obtain ⟨x,hx,hk⟩ := (realized_tips hp).mp ht
  obtain ⟨hy,hn⟩ := dyadic_off_copy hp hx
  obtain ⟨d,⟨_,hk',hf⟩,_⟩ := decoration_component P hy hn
  have hh := hf _ sdiff_subset hm.2 ⟨hy,fun h => hn (he h)⟩ (by
    obtain ⟨p,hp',hn'⟩ := hc.1
    exact ⟨p,⟨P.locus_subset hp',hn'⟩,hp'⟩)
  have e := singleton_eq_singleton_iff.mp (hk'.symm.trans hk)
  exact hh.2 (e.symm ▸ hr)

/-- A tip is precisely a cut point of M that does not disconnect the
copy. No angle data, tuning inverse or landing hypothesis in the test. -/
theorem tip_iff_cut (hp : P ≠ cusp) (hr : r ∈ P.locus) :
    r ∈ tunedTips P ↔ IsConnected (P.locus \ {r}) ∧ ¬ IsConnected (mandelbrotSet \ {r}) := by
  have hh := fun hc => deletion_iff hp (singleton_subset_iff.mpr hr) hc
  constructor
  · intro ht
    have hc := (tip_iff_wall hp hr).mp ht |>.1
    exact ⟨hc,fun hm => disjoint_left.mp ((hh hc).mp hm) (mem_singleton _) ht⟩
  rintro ⟨hc,hm⟩
  by_contra ht
  exact hm ((hh hc).mpr (disjoint_singleton_left.mpr ht))

end LeanLibrary.Schleicher
