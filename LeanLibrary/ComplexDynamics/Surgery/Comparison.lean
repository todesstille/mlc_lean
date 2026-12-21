module

public import LeanLibrary.ComplexDynamics.Surgery.Quadratic

/-! Hybrid comparison after transport of a smaller filled set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet
  LeanLibrary.MarkedStraightening LeanLibrary.PolynomialLikeReturn
variable {K D V : Set ℂ} {P Q : ℂ[X]} {α β c : ℂ}

variable {L : Set ℂ} {e t : ℂ} {F G J : ℂ ≃ₜ ℂ}

/-- A normalized hybrid chart on the plane. -/
structure Realizes (f : ℂ → ℂ) (K : Set ℂ) (c : ℂ) (H : ℂ ≃ₜ ℂ) : Prop where
  plane : PlaneQC H
  hybrid : HybridStraightening f K (quadraticPoly c) H.toOpenPartialHomeomorph

theorem Realizes.topological (h : Realizes f K c H) : Straightens f K c H :=
  marked h.hybrid

theorem Realizes.compact (h : Realizes f K c H) : IsCompact K :=
  h.hybrid.toChart.compact (natDegree_quadraticPoly c).ge

theorem Realizes.unique (h : Realizes f K c H) (hk : IsConnected K)
    (h' : Realizes f K e F) : c = e ∧ EqOn H F K :=
  quadratic_unique hk h.hybrid h'.hybrid

theorem realizes_of_restriction
    (h : ∃ D V, QuadraticLike f D V ∧ staysIn f D = K) :
    ∃ c H, Realizes f K c H := by
  obtain ⟨_,_,hq,rfl⟩ := h
  obtain ⟨c,H,hH,hh,_⟩ := quadratic_straightening hq
  exact ⟨c,H,hH,hh⟩

theorem trace_subset (h : TraceOn K f) (hs : L ⊆ K) : TraceOn L f := by
  obtain ⟨U,A,hu,hc,hw,hm,ht⟩ := h
  exact ⟨U,A,hs.trans hu,hc,hw,hm,ae_restrict_of_ae_restrict_of_subset hs ht⟩

theorem Realizes.transition (h : Realizes f K c H) (h' : Realizes g L e G) (hs : L ⊆ K) :
    TraceOn (H '' L) (H.symm.trans G) := by
  have hc := h'.compact.image H.continuous
  exact transition_trace (h:=H) (f:=H.symm) (g:=G) (trace_subset h.hybrid.trace hs) h'.hybrid.trace
    (h.plane.local_bounds hc.isBounded).2 h'.compact hc
    (by rintro _ ⟨x,hx,rfl⟩; simpa using hx) isOpen_univ (subset_univ _) (fun _ _ => H.apply_symm_apply _)

theorem direct_transition (hh : PlaneQC H) (hg : PlaneQC G) {x : ℂ} (hx : x ∈ L) :
    DirectAt (H.symm.trans G) (H '' L) (H x) := by
  obtain ⟨U,l,hu,hu',hl,hel⟩ := hh.direct L x hx
  obtain ⟨W,m,hw,hw',hm,hem⟩ := hg.direct L x hx
  let V := H.symm ⁻¹' (U ∩ W)
  have he : MapsTo H.symm (V ∩ (H '' L)ᶜ) ((U ∩ W) ∩ Lᶜ) :=
    fun z hz => ⟨hz.1,fun hn => hz.2 ⟨H.symm z,hn,H.apply_symm_apply z⟩⟩
  refine ⟨V,(m ∘ H.symm) - (l ∘ H.symm),(hu.inter hw).preimage H.symm.continuous,?_,
    (hm.comp H.symm.continuous.continuousOn (he.mono_right (fun _ hz => ⟨hz.1.2,hz.2⟩))).sub
      (hl.comp H.symm.continuous.continuousOn (he.mono_right (fun _ hz => ⟨hz.1.1,hz.2⟩))),?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact show H.symm (H z) ∈ U ∩ W by rw [H.symm_apply_apply]; exact ⟨hu' hz,hw' hz⟩
  intro z hz
  have hz' := he hz
  have hn : H.symm z - x ≠ 0 := sub_ne_zero.mpr (fun e => hz'.2 (e.symm ▸ hx))
  simp only [Pi.sub_apply,comp_apply,Complex.exp_sub,hem _ ⟨hz'.1.2,hz'.2⟩,
    hel _ ⟨hz'.1.1,hz'.2⟩,Homeomorph.trans_apply,H.apply_symm_apply,H.symm_apply_apply]
  exact div_div_div_cancel_right₀ hn _ _

/-- Straightening after a change of dynamical plane. The transition
only needs the topological conjugacy on the transported set. We derive
its trace and compare it with the independently constructed chart J. -/
theorem Realizes.compare {r : ℂ → ℂ} (h : Realizes f K c H) (h' : Realizes g L e G)
    (hs : L ⊆ K) (hl : IsConnected L)
    (ht : Straightens r (H '' L) e (H.symm.trans G))
    (hj : Realizes r (H '' L) t J) :
    t = e ∧ ∀ z ∈ L, J (H z) = G z := by
  obtain ⟨x,hx⟩ := hl.nonempty
  have ha := mem_image_of_mem H hx
  obtain ⟨a,b,hab,he⟩ := unique_of_anchor le_rfl (natDegree_quadraticPoly t)
    (natDegree_quadraticPoly e) (hl.image H H.continuous.continuousOn)
    hj.hybrid.toChart (chart_of_straightens ht) hj.hybrid.trace (h.transition h' hs)
    hj.hybrid.inverseQC ha (hj.hybrid.positive _ ha) (direct_transition h.plane h'.plane hx)
  obtain ⟨hc,rfl,rfl⟩ := quadratic_affine hab
  refine ⟨hc,fun z hz => ?_⟩
  have hh : (H.symm.trans G) (H z) = 1 * J (H z) + 0 := he _ (mem_image_of_mem H hz)
  simpa using hh.symm

/-- The parameter of any quadratic-like representative on the
transported filled set is the original deeper parameter. -/
theorem Realizes.compose {r : ℂ → ℂ} (h : Realizes f K c H) (h' : Realizes g L e G)
    (hs : L ⊆ K) (hl : IsConnected L)
    (ht : Straightens r (H '' L) e (H.symm.trans G))
    (hr : ∃ D V, QuadraticLike r D V ∧ staysIn r D = H '' L) :
    (∃ J, Realizes r (H '' L) e J) ∧
    ∀ t J, Realizes r (H '' L) t J → t = e ∧ ∀ z ∈ L, J (H z) = G z := by
  obtain ⟨t,J,hJ⟩ := realizes_of_restriction hr
  have he := (h.compare h' hs hl ht hJ).1
  exact ⟨⟨J,he ▸ hJ⟩,fun _ _ => h.compare h' hs hl ht⟩

end LeanLibrary.Surgery
