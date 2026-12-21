module

public import LeanLibrary.ComplexDynamics.Surgery.Sublevel

/-! Choosing nested full continua directly from the polynomial-like domains. -/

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

open LeanLibrary.ConformalPullback

theorem compact_join (hs : IsSimplyConnected D) (hx : z ∈ D)
    (ht : K.Finite) (hk : K ⊆ D) :
    ∃ S : Set ℂ, IsCompact S ∧ IsConnected S ∧ z ∈ S ∧ K ⊆ S ∧ S ⊆ D := by
  induction K, ht using Set.Finite.induction_on with
  | empty => exact ⟨{z},isCompact_singleton,isConnected_singleton, rfl,empty_subset _,
      singleton_subset_iff.mpr hx⟩
  | @insert w K _ _ ih =>
    obtain ⟨S,hc,hs',hz,hKS,hSD⟩ := ih ((subset_insert _ _).trans hk)
    obtain ⟨p,hp⟩ := hs.isPathConnected.joinedIn _ hx _ (hk (mem_insert w K))
    refine ⟨S ∪ range p,hc.union (isCompact_range p.continuous),
      hs'.union ⟨z,hz,0,p.source⟩ (isConnected_range p.continuous),Or.inl hz,
      insert_subset (Or.inr ⟨1,p.target⟩) (hKS.trans subset_union_left),
      union_subset hSD (range_subset_iff.mpr hp)⟩

theorem riemann_proper (ho : IsOpen V) (h : IsNormalizedRiemannMapOn g V y) :
    ProperToDisk V g := by
  have ha := h.differentiableOn.analyticOnNhd ho
  have hc : ConformalOn g V unitBall := by
    refine ⟨ho,isOpen_ball,ha,?_,h.bijOn⟩
    intro w hw
    exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha w hw)).mp
      ⟨V,ho.mem_nhds hw,h.bijOn.injOn⟩
  refine ⟨ho,ha,h.bijOn.mapsTo,fun r hr => ?_⟩
  have he : lowSet V g r = pullDomain g V (closedBall 0 r) := by
    ext z
    simp [lowSet,pullDomain]
  rw [he]
  exact compact_lift hc (isCompact_closedBall _ _) (closedBall_subset_ball hr)

theorem proper_composition (h : PolynomialLike f D V) (hg : ProperToDisk V g) :
    ProperToDisk D (g ∘ f) := by
  obtain ⟨⟨ho,_⟩,_,_,_,hf,him,hc⟩ := h
  have hm : MapsTo f D V := mapsTo_iff_image_subset.mpr him.le
  refine ⟨ho,hg.analytic.comp (hf.analyticOnNhd ho) hm,hg.maps.comp hm,fun r hr => ?_⟩
  have he : lowSet D (g ∘ f) r = D ∩ f ⁻¹' lowSet V g r :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, hm h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he]
  exact hc _ (hg.compact r hr) (fun _ hz => hz.1)

theorem encloses (h : ProperToDisk V g) (hc : IsCompact K) (hn : K.Nonempty) (hk : K ⊆ V) :
    ∃ r < 1, K ⊆ lowSet V g r := by
  obtain ⟨w,hw,hm⟩ := hc.exists_isMaxOn hn (h.analytic.continuousOn.norm.mono hk)
  exact ⟨‖g w‖,mem_ball_zero_iff.mp (h.maps (hk hw)),fun _ hz => ⟨hk hz,hm hz⟩⟩

/-- A common sublevel in the Riemann disk encloses the source closure and
the images of paths joining all points of a regular fiber. Thus both
compact sets have exterior charts, regardless of connectivity of the
dynamical filled set. -/
theorem exists_presentation (h : PolynomialLike f D V) (hy : y ∈ V)
    (hF : Fiber f D y d) (hd : 2 ≤ d) :
    ∃ A B, Presentation f D A B d ∧ Nonempty (Exterior A) ∧ Nonempty (Exterior B) := by
  have ⟨⟨hDo,hVo⟩,⟨hDb,hVb⟩,⟨hDs,hVs⟩,hDV,hf,him,_⟩ := h
  have hm : MapsTo f D V := mapsTo_iff_image_subset.mpr him.le
  have hfib : 1 < (D ∩ f ⁻¹' {y}).ncard := hF.card.symm ▸ hd
  have hfin := finite_of_ncard_ne_zero (show (D ∩ f ⁻¹' {y}).ncard ≠ 0 by omega)
  obtain ⟨a,b,ha,hb,hne⟩ := (one_lt_ncard_iff hfin).mp hfib
  obtain ⟨K,hK,hconn,_,hsub,hKD⟩ := compact_join hDs ha.1 hfin inter_subset_left
  have hv : V ≠ univ := fun he => NormedSpace.unbounded_univ ℂ ℂ (he ▸ hVb)
  obtain ⟨g,hg⟩ := exists_isNormalizedRiemannMapOn hVo hVs hv hy
  have hY := riemann_proper hVo hg
  have hX := proper_composition h hY
  obtain ⟨r,hr,hB⟩ := encloses hY
    ((hDb.isCompact_closure.union (hK.image_of_continuousOn
      (hf.continuousOn.mono hKD))).union (isCompact_singleton (x:=y)))
    ⟨y,Or.inr rfl⟩
    (union_subset (union_subset hDV (image_subset_iff.mpr (hKD.trans hm)))
      (singleton_subset_iff.mpr hy))
  let A := lowSet D (g ∘ f) r
  let B := lowSet V g r
  have hKA : K ⊆ A := fun _ hz => ⟨hKD hz,(hB (Or.inl (Or.inr (mem_image_of_mem f hz)))).2⟩
  have hDB : D ⊆ B := fun _ hz => hB (Or.inl (Or.inl (subset_closure hz)))
  have hyB : y ∈ B := hB (Or.inr rfl)
  have hcA : IsConnected A := low_connected hX hr hconn hKA fun w hw he =>
    hsub ⟨hw,hg.bijOn.injOn (hm hw) hy (he.trans hg.map_base.symm)⟩
  have hcB : IsConnected B := low_connected hY hr isConnected_singleton
    (singleton_subset_iff.mpr hyB) fun w hw he => hg.bijOn.injOn hw hy (he.trans hg.map_base.symm)
  exact ⟨A,B,⟨hDo,hDs,hf,fun _ hz => hz.1,hDB,fun _ hz =>
      ⟨fun h => ⟨hz,h.2⟩,fun h => ⟨hm hz,h.2⟩⟩,y,hyB,hF⟩,
    exterior_of_full (hX.compact r hr) hcA (low_full hX hDs hr)
      (hKA (hsub ha)) (hKA (hsub hb)) hne.symm,
    exterior_of_full (hY.compact r hr) hcB (low_full hY hVs hr)
      (hDB ha.1) (hDB hb.1) hne.symm⟩

end LeanLibrary.Surgery
