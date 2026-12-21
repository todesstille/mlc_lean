module

public import LeanLibrary.ComplexDynamics.Schleicher.TipTime

/-! Finite boundaries of simultaneous critical-orbit tests. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.PeriodicParameterPair
open LeanLibrary.Tuning.Root LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.CriticalVisits LeanLibrary.PhaseCoincidence

variable {x y z u : ℂ} {U : Set ℂ}
variable {P R : Root} {α β : ℝ} {a d w : ℂ} {m n : ℕ}
variable {C : Set ℂ}
variable {j i : ℕ}

/-- Closed outside approximation at a finite return-test depth. -/
def failedBlock (α β : ℝ) (m : ℕ) (w : ℂ) (j : ℕ) :=
  closure (mandelbrotSet \ ⋂ i ∈ Iic j, sampleRegion α β m i w)

theorem failed_subset : failedBlock α β m w j ⊆ mandelbrotSet :=
  closure_minimal sdiff_subset isClosed_mandelbrotSet

private theorem failed_boundary (hz : z ∈ failedBlock α β m w j) :
    ∃ i ≤ j, sampleRegion α β m i w ∉ 𝓝[mandelbrotSet] z := by
  by_contra! h
  have hh : ⋂ i ∈ Iic j, sampleRegion α β m i w ∈ 𝓝[mandelbrotSet] z :=
    (Filter.biInter_mem (finite_Iic j)).mpr h
  have hf : ∃ᶠ y in 𝓝[mandelbrotSet] z, y ∉ ⋂ i ∈ Iic j, sampleRegion α β m i w :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp hz).mono
      (fun _ hy => ⟨hy.2,hy.1⟩))
  exact hf ((eventually_mem_set.mpr hh).mono fun _ hy hn => hn hy)

private theorem test_contact (hw : WakeData α β m w) (hz : z ∈ failedBlock α β m w j)
    (ht : z ∈ ⋂ i ∈ Iic j, sampleRegion α β m i w) :
    z ∈ returnLocus α β m w ∧ (z = w ∨ ∃ i ≤ j, returnSample m (i+1) z = wakeMark α z) := by
  by_cases hn : z = w
  · exact ⟨hn.symm ▸ (return_locus_compact hw).2.2,Or.inl hn⟩
  obtain ⟨i,hi,he⟩ := failed_boundary hz
  have hs := mem_iInter₂.mp ht i hi
  have ho : z ∈ openWake α β w := (hs.resolve_left hn).1.2
  obtain ⟨_,U,_,_,G⟩ := milnor_geometry hw (failed_subset hz) ho
  have ht' (k : ℕ) : z ∈ sampleRegion α β m k w ↔ returnSample m k z ∈ closure U :=
    (inside_sample hw (failed_subset hz) ho).trans (test_by_piece G.marked)
  have hb : returnSample m i z ∈ frontier U := by
    by_contra h
    exact he (sample_neighborhood hw ho G.marked ((ht' i).mp hs) h)
  have hf := (sample_on_frontier G.marked hb).1
  refine ⟨mem_iInter.mpr ?_,Or.inr ⟨i,hi,hf⟩⟩
  intro l
  rcases le_or_gt l j with h|h
  · exact mem_iInter₂.mp ht l h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ l by omega)
  apply (ht' l).mpr
  rw [hk,Nat.add_comm,returnSample,iterate_add_apply]
  change ((quadraticMap z)^[m+1])^[k] (returnSample m (i+1) z) ∈ closure U
  rw [hf]
  exact (trapped_cycle G.piece).vertex.2 k

theorem failed_open (hw : WakeData α β m w) (hz : z ∈ failedBlock α β m w j)
    (ht : z ∉ returnLocus α β m w) : failedBlock α β m w j ∈ 𝓝[mandelbrotSet] z := by
  have ho : IsClosed (⋂ i ∈ Iic j, sampleRegion α β m i w) :=
    isClosed_biInter fun i _ => (sample_compact hw i).isClosed
  exact mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ho.isOpen_compl.mem_nhds
      (fun h => ht (test_contact hw hz h).1)))) subset_closure

theorem failed_finite (hw : WakeData α β m w) (j : ℕ) :
    (failedBlock α β m w j ∩ returnLocus α β m w).Finite := by
  have hf := (finite_Iic j).biUnion fun i _ => (finite_return_frontier hw i).finite
  refine hf.subset ?_
  rintro z ⟨hz,ht⟩
  obtain ⟨i,hi,he⟩ := failed_boundary hz
  exact mem_iUnion₂.mpr ⟨i,hi,by
    by_contra hn
    exact he ((finite_return_frontier hw i).holds z (mem_iInter.mp ht i) hn)⟩

theorem failed_tip (hw : WakeData α β m P.point) (d : mandelbrotSet)
    (hz : (P.onM d:ℂ) ∈ failedBlock α β m P.point j) :
    (d:ℂ) = 1/4 ∨ ∃ u, ‖u‖ = 1 ∧ u ≠ 1 ∧ squareIter (j+1) u = 1 ∧ ParameterLands u d := by
  have ht : (P.onM d:ℂ) ∈ returnLocus α β m P.point := by
    rw [← P.locus_eq hw,← P.range_onM]
    exact ⟨d,rfl⟩
  have hs := (P.wake_action hw).mp (P.onM_spec d)
  rcases (test_contact hw hz (mem_iInter₂.mpr fun i _ => mem_iInter.mp ht i)).2 with h|⟨i,hi,h⟩
  · exact Or.inl (hs.cusp.mpr h)
  rcases straighten_tip hw hs d.2 (Or.inr ⟨i,h⟩) with h'|⟨u,hu,hn,⟨n,he⟩,hl⟩
  · exact Or.inl h'
  have ha := (dyadic_mark hw hs hu hn he hl (i+1)).mp h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : i+1 ≤ j+1)
  refine Or.inr ⟨u,hu,hn,?_,hl⟩
  rw [hk,square_comp,ha]
  simp [squareIter]

theorem failed_attachment (hw : WakeData α β m P.point) (d : mandelbrotSet)
    (hz : (P.onM d:ℂ) ∈ failedBlock α β m P.point j) : (d:ℂ) ∈ attachmentTips := by
  rcases failed_tip hw d hz with h|⟨u,hu,hn,he,hl⟩
  · exact Or.inl h
  exact Or.inr ⟨u,hu,hn,⟨_,he⟩,hl⟩

private theorem tip_cut (hy : y ∈ mandelbrotSet)
    (ha : x ∈ attachmentTips) (hb : y ∈ attachmentTips) (hne : x ≠ y) : PeriodicCut x y := by
  by_contra hn
  have hi : y ∈ periodicFiber x := ⟨hy,hn⟩
  rcases ha with h|⟨u,hu,hn',⟨l,hl⟩,he⟩
  · rcases hb with h'|h'
    · exact hne ((show x = 1/4 from h).trans (Eq.symm h'))
    rw [show x = 1/4 from h,cusp_periodic_fiber] at hi
    exact dyadic_exterior h' hi
  rw [dyadic_periodic_fiber hu hn' hl he,mem_singleton_iff] at hi
  exact hne hi.symm

/-- Two distinct attachment values cannot lie in the same connected
piece of the closed outside approximation, at *any* finite depth. -/
theorem failed_unique (h : P ≠ cusp) (hw : WakeData α β m P.point) (hc : IsPreconnected C)
    (hi : C ⊆ failedBlock α β m P.point j) : (C ∩ P.locus).Subsingleton := by
  rw [← P.range_onM]
  rintro _ ⟨hx,d,rfl⟩ _ ⟨hy,e,rfl⟩
  by_contra hn
  obtain ⟨R,g,hs⟩ := (periodic_iff d.2 e.2).mp (tip_cut e.2
    (failed_attachment hw d (hi hx)) (failed_attachment hw e (hi hy))
    (fun he => hn (by rw [show d = e from Subtype.ext he])))
  have hop := (tune_opposite h g d e).mpr hs
  have hm : C ⊆ mandelbrotSet := hi.trans failed_subset
  have hno : (P.tune R).point ∉ C := by
    intro ht
    have hr : R.point ∈ mandelbrotSet :=
      ((root_in_plane (frame g).wake).symm.subset (mem_singleton _)).1
    rw [← P.onM_root R hr] at ht
    rcases failed_attachment hw ⟨_,hr⟩ (hi ht) with hh|⟨u,hu,hn',⟨l,hl⟩,he⟩
    · exact nontrivial_root R.parabolic (Root.nontrivial.mpr g) hh
    exact dyadic_not_root hu hn' hl (landing_in_impression hu he) R rfl
  have hg := (frame (nonunit_tune h R)).wake
  exact hop.2.2 ((component_test hg (hm hx) (hm hy) hop.1 hop.2.1).mp
    (hc.subset_connectedComponentIn hx (fun z hz =>
      off_wall hg (hm hz) (fun he => hno (he ▸ hz))) hy))

end LeanLibrary.Schleicher
