module

public import LeanLibrary.ComplexDynamics.Schleicher.DecorationFiber

/-! Intersections of arbitrary subcontinua with families of full copies. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.CompactSides
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning.CriticalRay

variable {x y z r : ℂ} {B U M : Set ℂ}
variable {P : Root} {a : ℂ}
variable {K C : Set ℂ}
variable {S : Set ℂ}
variable {A : ℂ → ℂ}

/-- A side containing the whole copy whose frontier meets the
Mandelbrot set only at the contact of the discarded component. -/
theorem copy_cut (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    ∃ K, IsClosed K ∧ P.locus ⊆ K ∧ x ∉ K ∧ ∃ r, mandelbrotSet ∩ frontier K = {r} := by
  obtain ⟨r,hr,B,hb,hs⟩ := exterior_wall P hx hn
  have ht := tunedTips_subset P hr
  have he := hb.unique_contact ht hx hn hs
  have hr' := he.symm.subset (mem_singleton _)
  have hc : connectedComponentIn (mandelbrotSet \ P.locus) x ⊆ connectedComponentIn Bᶜ x :=
    connectedComponentIn_mono x (fun y hy => hb.off hy.1 (fun e => hy.2 (e.symm ▸ ht)))
  have hb' := hb.meets.symm.subset (mem_singleton _)
  have ho : r ∉ connectedComponentIn Bᶜ x := fun h => connectedComponentIn_subset _ _ h hb'.2
  refine ⟨(connectedComponentIn Bᶜ x)ᶜ,
    hb.line.closed.isOpen_compl.connectedComponentIn.isClosed_compl,?_,
    fun h => h (mem_connectedComponentIn hs.1),r,?_⟩
  · intro y hy
    by_cases h : y = r
    · exact h.symm ▸ ho
    exact (hs.2 _ hy h).2
  rw [frontier_compl]
  refine Subset.antisymm ((inter_subset_inter_right _ (cut_edge hb.line.closed)).trans
    hb.meets.subset) (singleton_subset_iff.mpr ⟨hb'.1,closure_mono hc hr'.1,?_⟩)
  exact fun h => ho (interior_subset h)

/-- Every point of M outside L can be cut off with one contact.
The cuts need not be nested and no countability is assumed. -/
theorem continuum_section (hc : IsConnected C) (hk : IsCompact C) (hi : C ⊆ mandelbrotSet)
    {L : Set ℂ} (hx : x ∈ C ∩ L)
    (ht : ∀ z ∈ mandelbrotSet, z ∉ L →
      ∃ K, IsClosed K ∧ L ⊆ K ∧ z ∉ K ∧ ∃ r, mandelbrotSet ∩ frontier K = {r}) :
    IsConnected (C ∩ L) := by
  let A := {K : Set ℂ | IsClosed K ∧ L ⊆ K ∧ ∃ r, mandelbrotSet ∩ frontier K = {r}}
  have he : C ∩ L = C ∩ ⋂₀ A := by
    refine Subset.antisymm (inter_subset_inter_right C (subset_sInter fun K h => h.2.1)) ?_
    rintro z ⟨hz,hm⟩
    refine ⟨hz,?_⟩
    by_contra hn
    obtain ⟨K,hk',hs,ho,hr⟩ := ht z (hi hz) hn
    exact ho (mem_sInter.mp hm K ⟨hk',hs,hr⟩)
  rw [he]
  exact retained_continuum hc hk hi hx.1 (fun _ h => ⟨h.1,h.2.1 hx.2,h.2.2⟩)

theorem continuum_copies (hc : IsConnected C) (hk : IsCompact C) (hi : C ⊆ mandelbrotSet)
    {A : Set Root} (hx : x ∈ C) (ha : ∀ P ∈ A, x ∈ P.locus) :
    IsConnected (C ∩ ⋂ P ∈ A, P.locus) := by
  apply continuum_section hc hk hi (x := x)
    ⟨hx,mem_iInter.mpr fun P => mem_iInter.mpr (ha P)⟩
  intro z hz hn
  simp only [mem_iInter] at hn
  push Not at hn
  obtain ⟨P,hp,ho⟩ := hn
  obtain ⟨K,hk',hs,he,hr⟩ := copy_cut P hz ho
  exact ⟨K,hk',Subset.trans (iInter₂_subset P hp) hs,he,hr⟩

theorem continuum_copy (P : Root) (hc : IsConnected C) (hk : IsCompact C)
    (hi : C ⊆ mandelbrotSet) (hx : x ∈ C ∩ P.locus) : IsConnected (C ∩ P.locus) :=
  continuum_section hc hk hi hx (fun _ hz hn => copy_cut P hz hn)

/-- No diameter or shrinking hypothesis on the deep fiber. -/
theorem continuum_deep_fiber (h : DeepReturns x) (hc : IsConnected C) (hk : IsCompact C)
    (hi : C ⊆ mandelbrotSet) (hy : y ∈ C ∩ fiber x) : IsConnected (C ∩ fiber x) := by
  rw [(deep_fibers h).2] at hy ⊢
  exact continuum_copies hc hk hi (A := {P | x ∈ P.locus}) hy.1
    (fun P hp => mem_iInter₂.mp hy.2 P hp)

/-- Local connectedness at a point passes to a subset through that point
if intersections with all subcontinua through the point are connected. -/
theorem local_section (h : ConnectedAtPoint mandelbrotSet x) (hi : x ∈ S)
    (hs : S ⊆ mandelbrotSet)
    (ht : ∀ C : Set ℂ, IsConnected C → IsCompact C → C ⊆ mandelbrotSet → x ∈ C →
      IsConnected (C ∩ S)) : ConnectedAtPoint S x := by
  refine ⟨hi,fun U hu => ?_⟩
  obtain ⟨V,hv,hvu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨K,hk,hc,hkv⟩ := exists_mem_nhds_isClosed_subset hv
  obtain ⟨C,hx,he,ha⟩ := h.2 _ (mem_nhdsWithin_of_mem_nhds hk)
  have hm := closure_minimal (he.trans inter_subset_left) isClosed_mandelbrotSet
  have hn := closure_minimal (he.trans inter_subset_right) hc
  refine ⟨closure C ∩ S,inter_mem (mem_of_superset ((nhdsWithin_mono x hs) hx)
    subset_closure) self_mem_nhdsWithin,?_,ht _ ha.closure
    (isCompact_mandelbrotSet.of_isClosed_subset isClosed_closure hm) hm
    (subset_closure (mem_of_mem_nhdsWithin h.1 hx))⟩
  exact fun z hz => ⟨hz.2,hvu ⟨hkv (hn hz.1),hz.2⟩⟩

theorem local_in_copy (h : ConnectedAtPoint mandelbrotSet x) (hi : x ∈ P.locus) :
    ConnectedAtPoint P.locus x :=
  local_section h hi P.locus_subset (fun _ hc hk hm hx => continuum_copy P hc hk hm ⟨hx,hi⟩)

theorem local_in_deep_fiber (h : DeepReturns x) (hy : y ∈ fiber x)
    (hl : ConnectedAtPoint mandelbrotSet y) : ConnectedAtPoint (fiber x) y :=
  local_section hl hy (fun _ hz => hz.1)
    (fun _ hc hk hm hz => continuum_deep_fiber h hc hk hm ⟨hz,hy⟩)

end LeanLibrary.Schleicher
