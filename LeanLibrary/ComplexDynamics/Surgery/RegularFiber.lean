module

public import LeanLibrary.ComplexDynamics.Surgery.Existence

/-! Existence of a regular fiber with at least two points for any noninjective polynomial-like map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

open LeanLibrary.ProperDiskMap LeanLibrary.PolynomialLikeReturn
variable {U V K : Set ℂ} {y : ℂ}

theorem open_polynomial_like (h : PolynomialLike f D V) (hs : U ⊆ D) (ho : IsOpen U) :
    IsOpen (f '' U) := by
  have ⟨⟨hDo,hVo⟩,⟨_,hVb⟩,⟨_,hVs⟩,_,hf,him,_⟩ := h
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z,hz,rfl⟩
  have hv : V ≠ univ := fun he => NormedSpace.unbounded_univ ℂ ℂ (he ▸ hVb)
  have hy : f z ∈ V := him ▸ mem_image_of_mem f (hs hz)
  obtain ⟨g,hg⟩ := exists_isNormalizedRiemannMapOn hVo hVs hv hy
  have hn := locally_nonconstant (proper_composition h (riemann_proper hVo hg)) (hs hz)
  have ha := (hf.analyticOnNhd hDo _ (hs hz)).eventually_constant_or_nhds_le_map_nhds
  exact (ha.resolve_left fun he => hn (he.mono fun _ hw => congrArg g hw))
    (Filter.image_mem_map (ho.mem_nhds hz))

theorem regular_value (h : PolynomialLike f D V) (hs : U ⊆ V) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ y ∈ U, Fiber f D y (D ∩ f ⁻¹' {y}).ncard ∧ (D ∩ f ⁻¹' {y}).Finite := by
  obtain ⟨⟨hDo,_⟩,_,_,_,hf,_,hp⟩ := h
  let S := {z ∈ D | deriv f z = 0}
  have ha := hf.analyticOnNhd hDo
  have hz : volume (f '' S) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fderiv ℝ f) (fun z hz =>
        ((ha z hz.1).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) ?_
    intro z hz
    have hh := (ha z hz.1).differentiableAt
    rw [fderiv_eq_wirtingerPartsCLM,wirtinger_det,hh.conjWirtingerDeriv_eq_zero,
      hh.wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv,hz.2]
    simp
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬ U ⊆ f '' S from fun h =>
    (ho.measure_pos volume hn).not_ge ((measure_mono h).trans_eq hz))
  have hr (z) (hz : z ∈ D) (he : f z = y) : deriv f z ≠ 0 :=
    fun hh => hy' ⟨z,⟨hz,hh⟩,he⟩
  refine ⟨y,hy,⟨hr,rfl⟩,(hp _ isCompact_singleton (singleton_subset_iff.mpr (hs hy))).finite
    (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)⟩
  intro z hz
  obtain ⟨A,hA,hi⟩ := (exists_injOn_nhds_iff_deriv_ne_zero (ha _ hz.1)).mpr (hr z hz.1 hz.2)
  have hzi := mem_interior_iff_mem_nhds.mpr hA
  refine ⟨interior A,isOpen_interior,Subset.antisymm (fun w hw => ?_)
    (singleton_subset_iff.mpr ⟨hzi,hz⟩)⟩
  exact hi (interior_subset hw.1) (interior_subset hzi)
    ((show f w = y from hw.2.2).trans (show f z = y from hz.2).symm)

theorem multiple_fiber (h : PolynomialLike f D V) (hn : ¬ InjOn f D) :
    ∃ (y : ℂ) (d : ℕ), y ∈ V ∧ Fiber f D y d ∧ 2 ≤ d := by
  have hex : ∃ a ∈ D, ∃ b ∈ D, f a = f b ∧ a ≠ b := by
    by_contra! h'
    exact hn fun a ha b hb he => h' a ha b hb he
  obtain ⟨a,ha,b,hb,he,hne⟩ := hex
  obtain ⟨U,W,hU,hW,hu,hw,hdis⟩ := t2_separation hne
  have h₁ := open_polynomial_like h inter_subset_left (h.1.1.inter hU)
  have h₂ := open_polynomial_like h inter_subset_left (h.1.1.inter hW)
  have hm : MapsTo f D V := mapsTo_iff_image_subset.mpr h.2.2.2.2.2.1.le
  obtain ⟨y,hy,hf,hfin⟩ := regular_value h
    (inter_subset_left.trans (image_mono inter_subset_left |>.trans hm.image_subset)) (h₁.inter h₂)
    ⟨f b,⟨a,⟨ha,hu⟩,he⟩,b,⟨hb,hw⟩,rfl⟩
  have hy' := (image_mono inter_subset_left |>.trans hm.image_subset) hy.1
  obtain ⟨⟨x,⟨hx,hx'⟩,he₁⟩,w,⟨hw,hW'⟩,he₂⟩ := hy
  exact ⟨y,_,hy',hf,(one_lt_ncard_iff hfin).mpr
    ⟨x,w,⟨hx,he₁⟩,⟨hw,he₂⟩,fun e => Set.disjoint_left.mp hdis (e ▸ hx') hW'⟩⟩

/-- The noninjective case without any supplied degree or regular value. -/
theorem straightening_of_not_injOn (h : PolynomialLike f D V) (hn : ¬ InjOn f D) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : Polynomial ℂ), 2 ≤ P.natDegree ∧
      (∃ y ∈ V, Fiber f D y P.natDegree) ∧ PlaneQC H ∧
      HybridStraightening f (staysIn f D) P H.toOpenPartialHomeomorph := by
  obtain ⟨y,d,hy,hr,hd⟩ := multiple_fiber h hn
  obtain ⟨H,P,hP,hH,hh⟩ := straightening h hy hr hd
  exact ⟨H,P,hP.symm ▸ hd,⟨y,hy,hP.symm ▸ hr⟩,hH,hh⟩

end LeanLibrary.Surgery
