module

public import LeanLibrary.ComplexDynamics.Schleicher.SmallWake

/-! Simultaneous removal of dyadic tips and the cusp. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.MandelbrotConnected
open LeanLibrary.Tuning LeanLibrary.ExternalEscape LeanLibrary.ClosedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.Tuning.Root LeanLibrary.CardioidPortrait

variable {x y z u r : ℂ} {M : Set ℂ}
variable {Q : Root} {a d : ℂ} {n : ℕ}
variable {K E C : Set ℂ}

/-- The nonzero dyadic directions, with the angular origin represented by 1. -/
def dyadicTips : Set ℂ :=
  {d | ∃ u : ℂ, ‖u‖ = 1 ∧ u ≠ 1 ∧ (∃ n, squareIter n u = 1) ∧ ParameterLands u d}

/-- In *any* subcontinuum C of M two points can be joined in C
while avoiding all nonzero dyadic tips other than the endpoints. -/
theorem prune_dyadics (hc : IsConnected C) (hk : IsCompact C) (hi : C ⊆ mandelbrotSet)
    (hx : x ∈ C) (hy : y ∈ C) :
    ∃ K ⊆ C, IsCompact K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K ∧ K ∩ dyadicTips ⊆ {x,y} := by
  let A := {L : Set ℂ | IsClosed L ∧ x ∈ L ∧ y ∈ L ∧ ∃ r, mandelbrotSet ∩ frontier L = {r}}
  refine ⟨C ∩ ⋂₀ A,inter_subset_left,hk.inter_right (isClosed_sInter fun _ h => h.1),
    retained_continuum hc hk hi hx (fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩),
    ⟨hx,mem_sInter.mpr fun _ h => h.2.1⟩,⟨hy,mem_sInter.mpr fun _ h => h.2.2.1⟩,?_⟩
  rintro d ⟨⟨_,hd⟩,u,hu,hn,⟨n,he⟩,hl⟩
  by_contra ho
  obtain ⟨Q,g,hs,hb,_⟩ := dyadic_small_wake hu hn he hl
    (Set.finite_singleton y |>.insert x).isClosed.isOpen_compl (show d ∈ ({x,y} : Set ℂ)ᶜ from ho)
    isOpen_univ (mem_univ _)
  have he' {z : ℂ} (hz : z ∈ mandelbrotSet) (hm : z ∈ ({x,y} : Set ℂ)) : z ∉ side g := by
    intro ht
    apply hb _ hm
    rw [wake_formula (frame g).wake]
    exact Or.inr ⟨hz,ht⟩
  have ha : (side g)ᶜ ∈ A :=
    ⟨(wake_open (frame g).wake).isClosed_compl,he' (hi hx) (mem_insert _ _),
      he' (hi hy) (by simp),Q.point,by rw [frontier_compl]; exact root_in_plane (frame g).wake⟩
  exact mem_sInter.mp hd _ ha hs

private theorem cardioid_link (hc : x ∈ closure mainCardioid) (hn : x ≠ 1/4) :
    ∃ K ⊆ mandelbrotSet, IsCompact K ∧ IsConnected K ∧ (0:ℂ) ∈ K ∧ x ∈ K ∧ (1/4:ℂ) ∉ K := by
  obtain ⟨a,ha,rfl⟩ := closed_cardioid_image.symm.subset hc
  let f (t : ℝ) := cardioidParam (t • a)
  have hf : Continuous f := cardioid_continuous.comp (continuous_id.smul continuous_const)
  have hr {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖t • a‖ ≤ t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right ht.1 (mem_closedBall_zero_iff.mp ha)
  refine ⟨f '' Icc (0:ℝ) 1,?_,isCompact_Icc.image hf,
    (isConnected_Icc zero_le_one).image f hf.continuousOn,
    ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f,cardioidParam]⟩,
    ⟨1,right_mem_Icc.mpr zero_le_one,by simp [f]⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
      (closed_cardioid_image.subset ⟨_,mem_closedBall_zero_iff.mpr ((hr ht).trans ht.2),rfl⟩)
  rintro ⟨t,ht,he⟩
  have h := closed_cardioid_injective (mem_closedBall_zero_iff.mpr ((hr ht).trans ht.2))
    (show (1:ℂ) ∈ BoundaryExtension.closedDisk by simp [BoundaryExtension.closedDisk])
    (he.trans at_cusp.symm)
  have hle := hr ht
  rw [h,norm_one] at hle
  rw [le_antisymm ht.2 hle] at he
  exact hn (by simpa [f] using he)

private theorem cusp_link (hx : x ∈ mandelbrotSet) (hn : x ≠ 1/4) :
    ∃ K ⊆ mandelbrotSet, IsCompact K ∧ IsConnected K ∧ (0:ℂ) ∈ K ∧ x ∈ K ∧ (1/4:ℂ) ∉ K := by
  by_cases ho : x ∈ closure mainCardioid
  · exact cardioid_link ho hn
  obtain ⟨Q,g,hs,hq⟩ := exterior_primary_wake hx ho
  have hw := (frame g).wake
  have hr := nontrivial_root Q.parabolic (Root.nontrivial.mpr g)
  obtain ⟨K,hK,hk,hc,h₀,h₁,h₂⟩ := cardioid_link hq hr
  obtain ⟨hu,hv⟩ := closed_wake_continuum hw
  rw [wake_formula hw] at hu hv
  refine ⟨_,union_subset hK (insert_subset ((root_in_plane hw).symm.subset (mem_singleton _)).1
    inter_subset_left),hk.union hu,hc.union ⟨Q.point,h₁,mem_insert _ _⟩ hv,
    Or.inl h₀,Or.inr (Or.inr ⟨hx,hs⟩),?_⟩
  rintro (h|h|h)
  · exact h₂ h
  · exact hr (Eq.symm h)
  exact wake_misses_cardioid hw (closed_cardioid_image.subset
    ⟨1,by simp [BoundaryExtension.closedDisk],at_cusp⟩) h.2

/-- Attachment values in the untuned plane in Schleicher's Theorem 3.1. -/
def attachmentTips : Set ℂ := insert (1/4) dyadicTips

theorem dyadic_exterior (hd : d ∈ dyadicTips) : d ∉ closure mainCardioid := by
  obtain ⟨u,hu,hn,⟨n,he⟩,hl⟩ := hd
  intro hi
  rw [← cusp_periodic_fiber] at hi
  have hj := periodic_same_side cusp_parameter hi
  rw [dyadic_periodic_fiber hu hn he hl,mem_singleton_iff] at hj
  exact dyadic_not_root hu hn he (landing_in_impression hu hl) cusp hj.symm

/-- Any two points remaining after the removal of an arbitrary subset
of the attachment values lie together in a compact connected subset. -/
theorem join_without_tips (he : E ⊆ attachmentTips)
    (hx : x ∈ mandelbrotSet \ E) (hy : y ∈ mandelbrotSet \ E) :
    ∃ K ⊆ mandelbrotSet \ E, IsCompact K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K := by
  have h : ∃ C ⊆ mandelbrotSet, IsCompact C ∧ IsConnected C ∧ x ∈ C ∧ y ∈ C ∧
      ((1/4:ℂ) ∈ E → (1/4:ℂ) ∉ C) := by
    by_cases h : (1/4:ℂ) ∈ E
    · obtain ⟨X,hX,hk,hc,h₀,h₁,h₂⟩ := cusp_link hx.1 (fun e => hx.2 (e.symm ▸ h))
      obtain ⟨Y,hY,hl,hr,h₀',h₁',h₂'⟩ := cusp_link hy.1 (fun e => hy.2 (e.symm ▸ h))
      exact ⟨_,union_subset hX hY,hk.union hl,hc.union ⟨0,h₀,h₀'⟩ hr,Or.inl h₁,Or.inr h₁',
        fun _ h' => h'.elim h₂ h₂'⟩
    exact ⟨_,Subset.rfl,isCompact_mandelbrotSet,mandelbrot_connected,hx.1,hy.1,fun e => (h e).elim⟩
  obtain ⟨C,hC,hk,hc,h₁,h₂,hn⟩ := h
  obtain ⟨K,hK,hl,hr,hx',hy',hd⟩ := prune_dyadics hc hk hC h₁ h₂
  refine ⟨K,fun z hz => ⟨hC (hK hz),fun h => ?_⟩,hl,hr,hx',hy'⟩
  rcases he h with h'|h'
  · rw [show z = 1/4 from h'] at h hz
    exact hn h (hK hz)
  rcases hd ⟨hz,h'⟩ with rfl|e
  · exact hx.2 h
  exact hy.2 ((mem_singleton_iff.mp e) ▸ h)

theorem punctures_connected (he : E ⊆ attachmentTips) : IsConnected (mandelbrotSet \ E) := by
  refine ⟨⟨0,zero_mem_mandelbrotSet,fun h => ?_⟩,isPreconnected_of_forall_pair ?_⟩
  · rcases he h with h|h
    · norm_num at h
    exact dyadic_exterior h (subset_closure zero_mem_mainCardioid)
  intro x hx y hy
  obtain ⟨K,hK,_,hc,hx',hy'⟩ := join_without_tips he hx hy
  exact ⟨K,hK,hx',hy',hc.isPreconnected⟩

end LeanLibrary.Schleicher
