module

public import LeanLibrary.ComplexDynamics.Schleicher.FailedBlock

/-! Point separation of every outside parameter from an entire tuned copy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.CompactSides
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning LeanLibrary.MarkedWake
open LeanLibrary.Tuning.Root LeanLibrary.CriticalReturnTests LeanLibrary.FiniteSeparation
open LeanLibrary.FiniteBoundaryNeighborhood

variable {x y z : ℂ} {U M : Set ℂ}
variable {P : Root} {α β : ℝ} {a b d w : ℂ} {m : ℕ}
variable {K E C : Set ℂ}
variable {j i : ℕ}

/-- A compact connected branch meeting the copy exactly at its
attachment. Removing the attachment makes this branch relatively
open and closed in the punctured ambient set. -/
structure AttachedPiece (P : Root) (x t : ℂ) (K : Set ℂ) : Prop where
  subset : K ⊆ mandelbrotSet
  compact : IsCompact K
  connected : IsConnected K
  contains : x ∈ K
  joint : K ∩ P.locus = {t}
  localMem : ∀ z ∈ K, z ≠ t → K ∈ 𝓝[mandelbrotSet] z

theorem failed_piece (h : P ≠ cusp) (hw : WakeData α β m P.point)
    (hx : x ∈ failedBlock α β m P.point j) :
    ∃ d : mandelbrotSet, (d:ℂ) ∈ attachmentTips ∧
      AttachedPiece P x (P.onM d) (connectedComponentIn (failedBlock α β m P.point j) x) := by
  let L := failedBlock α β m P.point j
  let K := connectedComponentIn L x
  have hk : IsCompact L := isCompact_mandelbrotSet.of_isClosed_subset isClosed_closure failed_subset
  have he : FiniteEdge mandelbrotSet L := by
    refine ⟨_,failed_finite hw j,?_⟩
    exact fun _ hz hn => failed_open hw hz (fun ht => hn ⟨hz,ht⟩)
  have hp : ClosedPiece L K :=
    component_piece mandelbrot_connected.isPreconnected failed_subset hk he hx
  have hi := hp.subset.trans failed_subset
  have hx' : x ∈ K := mem_connectedComponentIn hx
  have hc : IsConnected K := ⟨⟨x,hx'⟩,isPreconnected_connectedComponentIn⟩
  have ho : ∀ z ∈ K, z ∉ P.locus → K ∈ 𝓝[mandelbrotSet] z := by
    rw [P.locus_eq hw]
    exact fun _ hz hn => piece_neighborhood hp hz (failed_open hw (hp.subset hz) hn)
  have hu : (K ∩ P.locus).Nonempty := by
    by_contra hn
    have hh := closed_whole mandelbrot_connected.isPreconnected hi hp.closed hc.nonempty
      (fun z hz => ho z hz (fun ht => hn ⟨z,hz,ht⟩))
    let d : mandelbrotSet := ⟨1/4,cusp_parameter⟩
    exact hn ⟨_,hh (P.onM d).2,by rw [← P.range_onM]; exact ⟨d,rfl⟩⟩
  obtain ⟨z,hz,hz'⟩ := hu
  rw [← P.range_onM] at hz'
  obtain ⟨d,rfl⟩ := hz'
  have ht : (P.onM d:ℂ) ∈ K ∩ P.locus :=
    ⟨hz,by rw [← P.range_onM]; exact ⟨d,rfl⟩⟩
  have heq := failed_unique h hw hc.2 hp.subset
  exact ⟨d,failed_attachment hw d (hp.subset hz),hi,hk.of_isClosed_subset hp.closed hp.subset,
    hc,hx',heq.eq_singleton_of_mem ht,
    fun z hz hn => ho z hz (fun hh => hn (heq ⟨hz,hh⟩ ht))⟩

/-- A point separator for every exterior parameter. No shrinking
hypothesis is made on either the copy or its decorations. -/
theorem decoration (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    ∃ d : mandelbrotSet, (d:ℂ) ∈ attachmentTips ∧ ∃ K, AttachedPiece P x (P.onM d) K := by
  by_cases h : P = cusp
  · rw [h,cusp_locus] at hn
    exact (hn hx).elim
  have hw := (frame h).wake
  rw [P.locus_eq hw] at hn
  change x ∉ ⋂ i, sampleRegion (frame h).a (frame h).b (frame h).m i P.point at hn
  rw [mem_iInter] at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  obtain ⟨d,hd,hk⟩ := failed_piece h hw (j := j) (x := x)
    (subset_closure ⟨hx,fun ht => hj (mem_iInter₂.mp ht j self_mem_Iic)⟩)
  exact ⟨d,hd,_,hk⟩

/-- Every connected set in M from an exterior point to the copy
must pass through this particular attachment, even for noncompact sets. -/
theorem AttachedPiece.separates (h : AttachedPiece P x z K)
    (hc : IsPreconnected C) (hi : C ⊆ mandelbrotSet) (hx : x ∈ C)
    (hn : z ∉ C) : C ⊆ K := by
  have ho : ∀ w ∈ C ∩ K, K ∈ 𝓝[C] w := fun w hw =>
    nhdsWithin_mono w hi (h.localMem w hw.2 (fun e => hn (e ▸ hw.1)))
  have hh : C ∩ (K ∩ closure (C \ K)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro w ⟨hw,hw',ht⟩
    have hf : ∃ᶠ y in 𝓝[C] w, y ∉ K :=
      frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp ht).mono
        fun _ hy => ⟨hy.2,hy.1⟩)
    exact hf ((eventually_mem_set.mpr (ho w ⟨hw,hw'⟩)).mono fun _ hy hn' => hn' hy)
  have hs : C ⊆ K ∪ closure (C \ K) := fun w hw =>
    or_iff_not_imp_left.mpr fun hn' => subset_closure ⟨hw,hn'⟩
  exact ((isPreconnected_iff_subset_of_disjoint_closed.mp hc) K _
    h.compact.isClosed isClosed_closure hs hh).resolve_right (fun hs' =>
      Set.notMem_empty x (hh ▸ (show x ∈ C ∩ (K ∩ closure (C \ K)) from
        ⟨hx,h.contains,hs' hx⟩)))

theorem component_bump (hM : IsCompact M) (hc : IsPreconnected M) (hx : x ∈ M \ E) (hk : IsCompact E) (hn : E.Nonempty)
    (hi : E ⊆ M) :
    (closure (connectedComponentIn (M \ E) x) ∩ E).Nonempty := by
  let D := connectedComponentIn (M \ E) x
  have hd : IsCompact (closure D) := hM.of_isClosed_subset
    isClosed_closure (closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset)
      hM.isClosed)
  by_contra he
  obtain ⟨U,V,ho,ho',hu,hv,hs⟩ :=
    SeparatedNhds.of_isCompact_isCompact hd hk (disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp he))
  let L := M \ V
  have hL : IsCompact L := hM.diff ho'
  have hu' : x ∈ U := hu (subset_closure (mem_connectedComponentIn hx))
  have hl : x ∈ L := ⟨hx.1,disjoint_left.mp hs hu'⟩
  have hsub : connectedComponentIn L x ⊆ U :=
    (connectedComponentIn_mono x (sdiff_subset_sdiff Subset.rfl hv)).trans
      (subset_closure.trans hu)
  obtain ⟨A,hA,hp,ha⟩ := compact_exclusions (P := fun K => ClosedPiece L K ∧ x ∈ K)
    (hL.diff ho) (by
      intro y hy
      obtain ⟨K,hK,hx',hy'⟩ := piece_excludes hL hl (fun h => hy.2 (hsub h))
      exact ⟨K,⟨hK,hx'⟩,hK.closed,hy'⟩)
  have hb : ClosedPiece L (L ∩ ⋂₀ A) := by
    clear ha
    induction A,hA using Set.Finite.induction_on with
    | empty => simpa using (show ClosedPiece L L from
        ⟨Subset.rfl,hL.isClosed,by simp⟩)
    | @insert K A _ _ ih =>
      rw [sInter_insert,inter_comm K,← inter_assoc]
      exact piece_inter (ih fun _ h => hp _ (mem_insert_of_mem _ h)) (hp K (mem_insert _ _)).1
  have hh : M ⊆ L ∩ ⋂₀ A := by
    refine closed_whole hc (hb.subset.trans sdiff_subset) hb.closed
      ⟨x,hl,mem_sInter.mpr fun _ h => (hp _ h).2⟩ ?_
    intro z hz
    have hz' : z ∈ U := by
      by_contra h
      obtain ⟨K,hk',ht⟩ := ha z ⟨hz.1,h⟩
      exact ht (mem_sInter.mp hz.2 K hk')
    exact piece_neighborhood hb hz (mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz')))
      (fun _ hw => ⟨hw.1,disjoint_left.mp hs hw.2⟩))
  obtain ⟨z,hz⟩ := hn
  exact (hh (hi hz)).1.2 (hv hz)

private theorem bump (hx : x ∈ mandelbrotSet \ E) (hk : IsCompact E) (hn : E.Nonempty)
    (hi : E ⊆ mandelbrotSet) :
    (closure (connectedComponentIn (mandelbrotSet \ E) x) ∩ E).Nonempty := by
  exact component_bump isCompact_mandelbrotSet mandelbrot_connected.2 hx hk hn hi

theorem AttachedPiece.forced (h : AttachedPiece P x z K)
    (hc : IsPreconnected C) (hi : C ⊆ mandelbrotSet) (hx : x ∈ C)
    (ht : (C ∩ P.locus).Nonempty) : z ∈ C := by
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := ht
  have he : y = z := h.joint.subset ⟨h.separates hc hi hx hn hy,hy'⟩
  exact hn (he ▸ hy)

theorem AttachedPiece.closure_eq (h : AttachedPiece P x z K)
    (hn : x ∉ P.locus) :
    closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩ P.locus = {z} := by
  have hx : x ∈ mandelbrotSet \ P.locus := ⟨h.subset h.contains,hn⟩
  have hz := (h.joint.symm.subset (mem_singleton _)).2
  have hs := connectedComponentIn_subset (mandelbrotSet \ P.locus) x
  have hi := h.separates isPreconnected_connectedComponentIn (hs.trans sdiff_subset)
    (mem_connectedComponentIn hx) (fun he => (hs he).2 hz)
  have he := (inter_subset_inter_left P.locus (closure_minimal hi h.compact.isClosed)).trans
    h.joint.subset
  obtain ⟨y,hy⟩ := bump hx P.locus_compact ⟨z,hz⟩ P.locus_subset
  have hy' : y = z := he hy
  exact Subset.antisymm he (singleton_subset_iff.mpr (hy' ▸ hy))

/-- Each component outside a full copy attaches at exactly one point.
It is the tuned cusp or a tuned nonzero dyadic tip. Point separation
here does not require the existence of a separating rational ray pair. -/
theorem decoration_component (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    ∃! d : mandelbrotSet, (d:ℂ) ∈ attachmentTips ∧
      closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩ P.locus = {(P.onM d:ℂ)} ∧
      ∀ C ⊆ mandelbrotSet, IsPreconnected C → x ∈ C → (C ∩ P.locus).Nonempty → (P.onM d:ℂ) ∈ C := by
  obtain ⟨d,hd,K,hK⟩ := decoration P hx hn
  refine ⟨d,⟨hd,hK.closure_eq hn,fun _ hi hc hx' ht => hK.forced hc hi hx' ht⟩,?_⟩
  intro e he
  apply P.closedEmbedding_onM.injective
  apply Subtype.ext
  exact singleton_eq_singleton_iff.mp (he.2.1.symm.trans (hK.closure_eq hn))

end LeanLibrary.Schleicher
