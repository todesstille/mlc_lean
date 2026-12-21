module

public import LeanLibrary.ComplexDynamics.Schleicher.NestedTipCuts

/-! Cluster continua of the critical orbit over a parameter continuum. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.GreenContinuity LeanLibrary.Tuning.Root LeanLibrary.FiniteCutCore
open LeanLibrary.ExteriorLogarithm LeanLibrary.CyclicSectors LeanLibrary.ExternalPotential

variable {z : ℂ} {U : Set ℂ} {c d : ℂ} {C : Set ℂ} {i : ℕ} {k : ℕ}

/-- The component suffices even if it is not a relative neighborhood. -/
def patch (C : Set ℂ) (c : ℂ) (U : Set ℂ) := connectedComponentIn (C ∩ U) c

theorem patch_rigidity (hc : c ∈ C) (hk : IsCompact C) (ht : IsPreconnected C)
    (hu : U ∈ 𝓝 c) (hs : patch C c U ⊆ {c}) : C = {c} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hc)
  intro d hd
  by_contra hn
  obtain ⟨V,hv,hv',hi⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hu (isClosed_singleton.isOpen_compl.mem_nhds (show c ≠ d from Ne.symm hn)))
  let E := C \ V
  have he : c ∉ E := fun h => h.2 hi
  obtain ⟨x,hx,hx'⟩ := component_bump hk ht ⟨hc,he⟩ (hk.diff hv')
    (show E.Nonempty from ⟨d,hd,fun h => (hv h).2 (mem_singleton _)⟩) sdiff_subset
  have hh : C \ E ⊆ C ∩ U := fun _ h => ⟨h.1,(hv (Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩)).1⟩
  have heq : x = c := closure_minimal ((connectedComponentIn_mono c hh).trans hs)
    isClosed_singleton hx
  exact he (heq ▸ hx')

def returnGraph (c : ℂ) (C : Set ℂ) (i k : ℕ) (U : Set ℂ) :=
  closure (⋃ n : ℕ, (fun d => (d,(quadraticMap d)^[i+k*n] d)) '' patch C c U)

def limitGraph (c : ℂ) (C : Set ℂ) (i k : ℕ) :=
  ⋂ U ∈ 𝓝 c, returnGraph c C i k U

def orbitContinuum (c : ℂ) (C : Set ℂ) (i k : ℕ) :=
  Prod.snd '' limitGraph c C i k

theorem graph_member (hd : d ∈ patch C c U) (n : ℕ) :
    (d,(quadraticMap d)^[i+k*n] d) ∈ returnGraph c C i k U :=
  subset_closure (mem_iUnion.mpr ⟨n,d,hd,rfl⟩)

theorem graph_bound (hi : C ⊆ mandelbrotSet) :
    returnGraph c C i k U ⊆ mandelbrotSet ×ˢ closedBall (0:ℂ) 2 := by
  apply closure_minimal _ (isClosed_mandelbrotSet.prod (isClosed_closedBall))
  intro z hz
  obtain ⟨n,d,hd,rfl⟩ := mem_iUnion.mp hz
  have hm := hi (show d ∈ C ∩ U from connectedComponentIn_subset _ _ hd).1
  exact ⟨hm,by simpa only [mem_closedBall,dist_zero_right] using radius_two hm (cycle_filled hm (i+k*n))⟩

theorem graph_compact (hi : C ⊆ mandelbrotSet) :
    IsCompact (limitGraph c C i k) := by
  apply (isCompact_mandelbrotSet.prod (isCompact_closedBall (0:ℂ) 2)).of_isClosed_subset
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure
  exact (iInter₂_subset univ univ_mem).trans (graph_bound hi)

theorem graph_center (hc : c ∈ C) :
    (c,(quadraticMap c)^[i] c) ∈ limitGraph c C i k := by
  refine mem_iInter₂.mpr fun U hU => ?_
  simpa only [Nat.mul_zero,add_zero] using graph_member (i := i) (k := k)
    (show c ∈ patch C c U from mem_connectedComponentIn ⟨hc,mem_of_mem_nhds hU⟩) 0

theorem graph_first {z : ℂ × ℂ} (hz : z ∈ limitGraph c C i k) : z.1 = c := by
  by_contra h
  obtain ⟨U,hu,hk,hi⟩ := exists_mem_nhds_isClosed_subset
    (isClosed_singleton.isOpen_compl.mem_nhds (show c ∉ ({z.1} : Set ℂ) from Ne.symm h))
  have hs : returnGraph c C i k U ⊆ Prod.fst ⁻¹' U := by
    refine closure_minimal ?_ (hk.preimage continuous_fst)
    intro w hw
    obtain ⟨n,d,hd,rfl⟩ := mem_iUnion.mp hw
    exact (show d ∈ C ∩ U from connectedComponentIn_subset _ _ hd).2
  exact hi (hs (mem_iInter₂.mp hz U hu)) (mem_singleton _)

theorem graph_shrink (hi : C ⊆ mandelbrotSet) {O : Set (ℂ × ℂ)}
    (ho : IsOpen O) (hh : limitGraph c C i k ⊆ O) :
    ∃ U ∈ 𝓝 c, returnGraph c C i k U ⊆ O := by
  let I := {U : Set ℂ // U ∈ 𝓝 c}
  let _inst : Nonempty I := ⟨⟨univ,univ_mem⟩⟩
  let A (U : I) := (returnGraph c C i k U.val)ᶜ
  have hd : Directed (· ⊆ ·) A := by
    have aux (U V : I) (h : V.val ⊆ U.val) : A U ⊆ A V :=
      compl_subset_compl.mpr (closure_mono (iUnion_mono fun n =>
        image_mono (connectedComponentIn_mono c (inter_subset_inter_right C h))))
    exact fun U V => ⟨⟨_,inter_mem U.2 V.2⟩,aux _ _ inter_subset_left,aux _ _ inter_subset_right⟩
  obtain ⟨U,hU⟩ := ((isCompact_mandelbrotSet.prod (isCompact_closedBall (0:ℂ) 2)).diff ho
    ).elim_directed_cover A (fun _ => isClosed_closure.isOpen_compl) (by
      intro z hz
      by_contra ht
      exact hz.2 (hh (mem_iInter₂.mpr fun U hU => Classical.byContradiction fun hn =>
        ht (mem_iUnion.mpr ⟨⟨U,hU⟩,hn⟩)))) hd
  exact ⟨U.val,U.2,fun z hz => Classical.byContradiction fun hn => hU ⟨graph_bound hi hz,hn⟩ hz⟩

theorem graph_connected (hi : C ⊆ mandelbrotSet) (hc : c ∈ C)
    (hp : IsPeriodicPt (quadraticMap c) k ((quadraticMap c)^[i] c)) :
    IsConnected (limitGraph c C i k) := by
  refine ⟨⟨_,graph_center hc⟩,connected_core_test (graph_compact hi) ?_⟩
  intro O ho hh
  obtain ⟨U,hU,hg⟩ := graph_shrink hi ho hh
  refine ⟨_,⟨⟨_,mem_iInter₂.mp (graph_center hc) U hU⟩,?_⟩,iInter₂_subset U hU,hg⟩
  apply IsPreconnected.closure
  apply isPreconnected_iUnion
  · refine ⟨(c,(quadraticMap c)^[i] c),mem_iInter.mpr fun n =>
      ⟨c,mem_connectedComponentIn ⟨hc,mem_of_mem_nhds hU⟩,?_⟩⟩
    dsimp only
    rw [add_comm,iterate_add_apply,(hp.mul_const n).eq]
  intro n
  have ht := (orbit_joint (i+k*n)).comp (continuous_id.prodMk continuous_id)
  exact isPreconnected_connectedComponentIn.image _ (continuous_id.prodMk ht).continuousOn

theorem orbit_mem (hz : z ∈ orbitContinuum c C i k) : (c,z) ∈ limitGraph c C i k := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := hz
  have he : a = c := graph_first ha
  exact he ▸ ha

theorem orbit_invariant :
    MapsTo ((quadraticMap c)^[k]) (orbitContinuum c C i k) (orbitContinuum c C i k) := by
  intro z hz
  refine ⟨(c,(quadraticMap c)^[k] z),mem_iInter₂.mpr fun U hU => ?_,rfl⟩
  let f := fun p : ℂ × ℂ => (p.1,(quadraticMap p.1)^[k] p.2)
  have he : MapsTo f (returnGraph c C i k U) (returnGraph c C i k U) := by
    apply MapsTo.closure _ (continuous_fst.prodMk (orbit_joint _))
    intro p hp
    obtain ⟨n,d,hd,rfl⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨n+1,d,hd,?_⟩
    dsimp only [f]
    rw [← iterate_add_apply,Nat.mul_succ,← add_assoc,add_comm k (i+k*n)]
  exact he (mem_iInter₂.mp (orbit_mem hz) U hU)

private theorem closed_filled_graph : IsClosed {p : ℂ × ℂ | p.2 ∈ filled p.1} := by
  have he : {p : ℂ × ℂ | p.2 ∈ filled p.1} = {p : ℂ × ℂ | potential p.1 p.2 = 0} :=
    Set.ext fun p => (potential_zero (c := p.1) (w := p.2)).symm
  rw [he]
  exact isClosed_eq continuous_green_pair continuous_const

theorem orbit_filled (hi : C ⊆ mandelbrotSet) (hz : z ∈ orbitContinuum c C i k) :
    z ∈ filled c := by
  have h : returnGraph c C i k univ ⊆ {p : ℂ × ℂ | p.2 ∈ filled p.1} := by
    refine closure_minimal ?_ closed_filled_graph
    intro w hw
    obtain ⟨n,d,hd,rfl⟩ := mem_iUnion.mp hw
    have hm : d ∈ C ∩ univ := connectedComponentIn_subset _ _ hd
    change (quadraticMap d)^[i+k*n] d ∈ filled d
    exact cycle_filled (hi hm.1) (i+k*n)
  change (c,z) ∈ {p : ℂ × ℂ | p.2 ∈ filled p.1}
  apply h
  exact mem_iInter₂.mp (orbit_mem hz) univ univ_mem

end LeanLibrary.Schleicher
