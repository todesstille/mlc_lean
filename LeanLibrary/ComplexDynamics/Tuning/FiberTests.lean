module

public import LeanLibrary.ComplexDynamics.Tuning.RegularCollar

/-! Holomorphic tests for a fiber of straightening, valid even when
the source has no nonrepelling cycle and the filled set has positive area. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}

variable {S W : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

variable {M : ℂ → ℂ ≃ₜ ℂ}

/-- The identities tested on the moving plane and on the fixed core. -/
def Matches (f F : ℂ → ℂ) (A : Set ℂ) (Q : ℂ ≃ₜ ℂ) (l : ℂ → ℂ) :=
  EqOn Q l Aᶜ ∧ ∀ z ∈ A, Q (f z) = F (Q z)

structure FiberTests (n : ℕ) (c d : ℂ) (K A W U : Set ℂ)
    (M : ℂ → ℂ ≃ₜ ℂ) (Z : ℂ → ℂ → ℂ) : Prop where
  core : K = staysIn ((quadraticMap c)^[n]) A
  openCore : IsOpen W
  inside : K ⊆ W
  gap : W ⊆ interior A
  motion : ∀ z, DifferentiableOn ℂ (fun t => M t z) U
  exterior : ∀ z, DifferentiableOn ℂ (fun t => Z t z) U
  invertible : ∀ t ∈ U, ∃ L : ℂ ≃ₜ ℂ, ⇑L = Z t ∧ EqOn L id W
  qc : ∀ t ∈ U, PlaneQC (M t)
  trace : ∀ t ∈ U, TraceOn K (M t)
  necessary : ∀ t ∈ U, ∀ J H, Realizes ((quadraticMap t)^[n]) J d H → J ⊆ W →
    Matches ((quadraticMap c)^[n]) ((quadraticMap t)^[n]) A (M t) (Z t) ∧
      ∃ (G H' : ℂ ≃ₜ ℂ), Realizes ((quadraticMap c)^[n]) K d G ∧
        Realizes ((quadraticMap t)^[n]) J d H' ∧ ∀ z, H' (M t z) = G z

theorem CollarData.patch (h : CollarData ((quadraticMap c)^[n]) g K A B U x φ)
    (hL : ⇑L = blend φ (liftAt c n) t)
    (hi : ContDiff ℝ 1 L.symm) (hd : ∀ z, 0 < (fderiv ℝ L.symm z).det)
    (ht : ∀ z ∈ tsupport φ, (quadraticMap t)^[n] (liftAt c n (t,z)) = (quadraticMap c)^[n] z) :
    EqOn L id Bᶜ ∧ ∃ P V, Extension ((quadraticMap t)^[n]) P (L '' A) B V x ∧
      ∀ z ∈ Aᶜ, P (L z) = g z := by
  let W := interior A ∪ (U ∩ interior {z | φ z = 1})
  have he := h.extension
  have hw : IsOpen W := isOpen_interior.union (he.domain.inter isOpen_interior)
  have ha : A ⊆ W := by
    intro z hz
    by_cases hn : z ∈ interior A
    · exact Or.inl hn
    have hc : z ∈ frontier A := by rw [he.inner.isClosed.frontier_eq]; exact ⟨hz,hn⟩
    exact Or.inr ⟨he.encloses hz,mem_interior_iff_mem_nhds.mpr (h.edge z hc)⟩
  have hu : W ⊆ U := union_subset (interior_subset.trans he.encloses) inter_subset_left
  have hl : EqOn L id Bᶜ := by
    rw [hL]
    exact fun z hz => (blend_outside (fun h' => hz (he.contained (h.support h'))) t).eq_of_nhds
  refine ⟨hl,?_⟩
  suffices hh : ∃ P, Extension ((quadraticMap t)^[n]) P (L '' A) B (L '' W) x ∧
      ∀ z ∈ Aᶜ, P (L z) = g z by
    obtain ⟨P,hP⟩ := hh
    exact ⟨P,_,hP⟩
  refine move_extension he ((differentiable_quadraticMap t).iterate n)
    hi hd hl hw ha hu ?_
  intro z hz hn
  have h₁ : φ z = 1 := interior_subset (hz.resolve_left (fun h => hn (interior_subset h))).2
  have hs : z ∈ tsupport φ := subset_closure (show z ∈ Function.support φ from ne_zero_of_eq_one h₁)
  rw [← he.agrees (hu hz),hL,blend,h₁,one_mul,add_sub_cancel,ht z hs]

theorem CollarData.tests (h : CollarData ((quadraticMap c)^[n]) g K A B U x φ)
    (hH : Realizes ((quadraticMap c)^[n]) K d H) (hd : d ∈ mandelbrotSet) :
    ∃ (r : ℝ) (W : Set ℂ) (M : ℂ → ℂ ≃ₜ ℂ) (Z : ℂ → ℂ → ℂ), 0 < r ∧
      FiberTests n c d K A W (ball c r) M Z := by
  let Z := blend φ (liftAt c n)
  let W := interior A \ tsupport φ
  have e := h.extension
  have hw : IsOpen W := isOpen_interior.sdiff (isClosed_tsupport φ)
  have hi : K ⊆ A := h.inside.trans (sdiff_subset.trans interior_subset)
  obtain ⟨heq,G,hg⟩ := Extension.chart e hH hd (hi.trans e.encloses)
    ((differentiable_quadraticMap c).iterate n)
  have he : K = staysIn ((quadraticMap c)^[n]) A := by
    refine Subset.antisymm (fun z hz i => hi ?_) fun z hz => heq.symm ▸
      show z ∈ staysIn ((quadraticMap c)^[n]) U from fun i => e.encloses (hz i)
    rw [heq] at hz ⊢
    exact stays_shift hz i
  obtain ⟨R,hR⟩ := e.outer.isBounded.subset_closedBall 0
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (uniform_lift h.smooth h.compact h.regular)
  have ht (t : ℂ) (hh : t ∈ ball c r) := hb (show dist t c < r from hh)
  obtain ⟨hco,hm⟩ := lift_coefficients (c:=c) (n:=n) h.smooth (isOpen_ball (x:=c) (ε:=r))
    (h.support.trans (e.contained.trans hR)) (fun t hh =>
      ⟨(ht t hh).1,fun z hz => ((ht t hh).2 z hz).1⟩)
  obtain ⟨M,hM,hM'⟩ := exterior_motion (a:=c) (n:=n) e.inner.isClosed
    (e.encloses.trans (e.contained.trans hR)) (he ▸ hH.compact) hco hm
  have fixed (t : ℂ) : EqOn (Z t) id W := fun z hz =>
    (blend_outside hz.2 t).eq_of_nhds
  refine ⟨r,W,M,Z,hr,he,hw,h.inside,sdiff_subset,hM,?_,?_,fun t hh => (hM' t hh).1,
    fun t hh => by rw [he]; exact (hM' t hh).2.1,?_⟩
  · intro z t hh
    by_cases hz : z ∈ tsupport φ
    · have ha := ((ht t hh).2 z hz).1.differentiableAt
      have hy : DifferentiableAt ℂ (fun a => liftAt c n (a,z)) t :=
        ha.comp t (differentiableAt_id.prodMk (differentiableAt_const _))
      exact ((differentiableAt_const z).add ((hy.sub_const z).const_mul (φ z))).differentiableWithinAt
    have hz' : φ z = 0 := notMem_support.mp fun ha => hz (subset_closure ha)
    simp only [Z,blend,hz',zero_mul,add_zero]
    exact (differentiableAt_const z).differentiableWithinAt
  · intro t hh
    obtain ⟨L,hl,_⟩ := small_homeo (ht t hh).1
    exact ⟨L,hl,by rw [hl]; exact fixed t⟩
  intro t hh J H' hH' hj
  obtain ⟨L,hl,_,hl',hp⟩ := small_homeo (ht t hh).1
  obtain ⟨ho,P,V,hp',h₁⟩ := h.patch hl hl' hp (fun z hz => ((ht t hh).2 z hz).2)
  have hJ : J ⊆ V := by
    intro z hz
    exact hp'.encloses ⟨z,interior_subset (hj hz).1,by rw [hl]; exact fixed t (hj hz)⟩
  obtain ⟨_,H'',h₂⟩ := Extension.chart hp' hH' hd hJ ((differentiable_quadraticMap t).iterate n)
  obtain ⟨hq,hL,hT,hE,hC,hG⟩ := hg.matching h₂ hd hi h.connected e hp' ho h₁
  rw [he] at hT
  rw [hl] at hE
  have he' := (hM' t hh).2.2 _ hq hL hT hE hC
  rw [← he']
  exact ⟨⟨hE,fun z hz => (hC z hz).eq_of_nhds⟩,G,H'',hg.chart,h₂.chart,fun z => hG (mem_univ z)⟩

theorem match_transfers (hH : Realizes f K d H) (hG : Realizes F J b G) (hb : b ∈ mandelbrotSet)
    (hK : K = staysIn f A) (ho : IsOpen W) (hJ : J ⊆ W)
    (hq : PlaneQC Q) (ht : TraceOn K Q) (hi : W ⊆ Q '' A)
    (he : ∀ z ∈ A, Q (f z) = F (Q z)) :
    Realizes F J d (Q.symm.trans H) := by
  have inv (z) (hz : z ∈ W) : Q.symm z ∈ A ∧ Q.symm (F z) = f (Q.symm z) := by
    obtain ⟨y,hy,rfl⟩ := hi hz
    rw [Q.symm_apply_apply,← he y hy,Q.symm_apply_apply]
    exact ⟨hy,rfl⟩
  have hmap : MapsTo F J J := by
    intro z hz
    obtain ⟨_,_,hi',he'⟩ := hG.topological.conjugates
    apply G.injective.mem_set_image.mp
    rw [hG.topological.filled_image,he' z (hi' hz)]
    exact (TrappedReturn.filled_iter_iff b (G z) 1).mpr
      (hG.topological.filled_image ▸ mem_image_of_mem G hz)
  have hqJ : MapsTo Q.symm J K := by
    intro z hz
    rw [hK]
    intro i
    have hh : f^[i] (Q.symm z) = Q.symm (F^[i] z) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [iterate_succ_apply',iterate_succ_apply',ih,(inv _ (hJ (hmap.iterate i hz))).2]
    rw [hh]
    exact (inv _ (hJ (hmap.iterate i hz))).1
  let L := Q.symm.trans H
  have hL : PlaneQC L := transition_plane hq hH.plane
  have hi' : J ⊆ Q '' K := fun z hz => ⟨_,hqJ hz,Q.apply_symm_apply _⟩
  have hT : TraceOn J L :=
    trace_subset (transition_trace (f:=Q.symm) (g:=H) (h:=Q) ht hH.hybrid.trace
      (hq.local_bounds (hH.compact.image Q.continuous).isBounded).2
      hH.compact (hH.compact.image Q.continuous)
      (by rintro _ ⟨z,hz,rfl⟩; simpa) isOpen_univ (subset_univ _)
      (fun z _ => Q.apply_symm_apply z)) hi'
  have htop : Straightens F J d L := by
    apply germ_straightens hb hG.topological
    obtain ⟨O,hO,hiO,hO'⟩ := hH.topological.conjugates
    intro z hz
    filter_upwards [ho.eventually_mem (hJ hz),
      Q.symm.continuous.continuousAt.eventually (hO.eventually_mem (hiO (hqJ hz)))] with w hw hw'
    change H (Q.symm (F w)) = quadraticMap d (H (Q.symm w))
    rw [(inv w hw).2,hO' _ hw']
  obtain ⟨O,hO,hJ',he'⟩ := htop.conjugates
  refine ⟨hL,⟨htop.filled_image,O,hO,hJ',subset_univ _,mapsTo_univ _ _,?_⟩,
    hL.direct J,hT,(hL.local_bounds (filled_compact d).isBounded).2⟩
  exact fun z hz => (he' z hz).trans (eval_quadraticPoly _ _).symm

theorem FiberTests.sufficient (h : FiberTests n c d K A W U M Z)
    (hH : Realizes ((quadraticMap c)^[n]) K d H)
    (ht : t ∈ U) (hG : Realizes ((quadraticMap t)^[n]) J b G)
    (hb : b ∈ mandelbrotSet) (hj : J ⊆ W)
    (he : Matches ((quadraticMap c)^[n]) ((quadraticMap t)^[n]) A (M t) (Z t)) :
    Realizes ((quadraticMap t)^[n]) J d ((M t).symm.trans H) := by
  obtain ⟨L,hl,hi⟩ := h.invertible t ht
  apply match_transfers hH hG hb h.core h.openCore hj (h.qc t ht) (h.trace t ht) _ he.2
  have ho : EqOn (M t) L Aᶜ := by rw [hl]; exact he.1
  rw [same_complement ho]
  exact fun z hz => ⟨z,interior_subset (h.gap hz),hi hz⟩

end Variation

end LeanLibrary.Tuning
