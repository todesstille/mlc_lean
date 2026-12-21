module

public import LeanLibrary.ComplexDynamics.Surgery.Comparison
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-! Transport of hybrid traces and orientation by a conformal change of phase. -/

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

open LeanLibrary.ConformalPullback
variable {r : ℂ → ℂ}

def localMap (hr : ConformalOn r D V) : OpenPartialHomeomorph ℂ ℂ :=
  ⟨⟨hr.bijective.toPartialEquiv r D V,hr.analytic.continuousOn,
    (conformal_inverse hr).continuousOn⟩,hr.source,hr.target⟩

theorem conformal_trace (hr : ConformalOn r D V) (hs : K ⊆ D)
    (hk : IsCompact K) (hm : MapsTo r K L) (hg : TraceOn L g) :
    TraceOn K (g ∘ r) := by
  obtain ⟨U,A,hu,hc,hw,he,ht⟩ := hg
  obtain ⟨t,ho,hi,hs',hb⟩ := exists_open_between_and_isCompact_closure hk
    (hr.analytic.continuousOn.isOpen_inter_preimage hr.source U.isOpen)
    (fun z hz => ⟨hs hz,hu (hm hz)⟩)
  let T : Opens ℂ := ⟨t,ho⟩
  have hd : closure t ⊆ D := hs'.trans inter_subset_left
  have htd : (T : Set ℂ) ⊆ D := subset_closure.trans hd
  have hmap : MapsTo r T U := fun _ h => (hs' (subset_closure h)).2
  have hdet (x) (hx : x ∈ D) : (fderiv ℝ r x).det ≠ 0 :=
    (analytic_det (hr.analytic _ hx).differentiableAt (hr.regular _ hx)).ne'
  have hf : ContDiffOn ℝ 1 r D :=
    (hr.analytic.differentiableOn.contDiffOn hr.source).restrict_scalars ℝ
  have ha := (he.mono_measure (Measure.restrict_mono
    (show r '' closure t ⊆ U from (show MapsTo r (closure t) U from
      fun _ h => (hs' h).2).image_subset) le_rfl)).comp_fderiv_restrict_of_isCompact
        hr.source hf (hr.bijective.injOn.mono hd) (fun x hx => hdet _ (hd hx)) hb hd
  refine ⟨T,_,hi,hc.comp (hr.analytic.continuousOn.mono htd) hmap,
    hw.comp_contDiffOn_diffeo (hf.mono htd) (hr.bijective.injOn.mono htd)
      (fun x hx => hdet _ (htd hx)) hmap,
    ha.mono_measure (Measure.restrict_mono subset_closure le_rfl),?_⟩
  have h' := (ae_restrict_iff' (hk.image_of_continuousOn
    (hr.analytic.continuousOn.mono hs)).measurableSet).mp
    (ae_restrict_of_ae_restrict_of_subset hm.image_subset ht)
  have h'' := ae_restrict_comp_of_differentiableOn volume hr.source
    (hf.differentiableOn one_ne_zero) hr.bijective.injOn hdet (mapsTo_univ _ _)
    (ae_restrict_of_ae h')
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h'',ae_restrict_mem hk.measurableSet]
    with z hz hz'
  have hlin := scalar_differential (B:=A (r z)) (hz (mem_image_of_mem r hz'))
  have had := (hr.analytic z (hs hz')).differentiableAt
  simp only [ContinuousLinearMap.comp_apply]
  rw [hlin (fderiv ℝ r z 1),hlin (fderiv ℝ r z I)]
  simp only [fderiv_eq_wirtingerPartsCLM,
    had.conjWirtingerDeriv_eq_zero,zero_apply,wirtingerPartsCLM_apply,
    smul_eq_mul,mul_zero,add_zero,one_mul,← mul_assoc,I_mul_I,neg_mul,add_neg_cancel]

theorem conformal_direct (hr : ConformalOn r D V) (hs : K ⊆ D) (hd : IsSimplyConnected D)
    (hb : BijOn r K L) {x : ℂ} (hx : x ∈ K) (hg : DirectAt g L (r x)) :
    DirectAt (g ∘ r) K x := by
  have hn : (0:ℂ) ∉ dslope r x '' D := by
    rintro ⟨z,hz,he⟩
    by_cases h : z = x
    · rw [h,dslope_same] at he
      exact hr.regular _ (hs hx) he
    rw [dslope_of_ne _ h,slope_def_field] at he
    exact div_ne_zero (sub_ne_zero.mpr fun e => h (hr.bijective.injOn hz (hs hx) e))
      (sub_ne_zero.mpr h) he
  obtain ⟨l,hl,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hd hr.source
    (hr.analytic.dslope x).continuousOn hn
  obtain ⟨U,m,ho,hi,hc,hm⟩ := hg
  have hmap : MapsTo r ((D ∩ r ⁻¹' U) ∩ Kᶜ) (U ∩ Lᶜ) := by
    intro z hz
    refine ⟨hz.1.2,fun hh => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hb.surjOn hh
    exact hz.2 ((hr.bijective.injOn (hs hw) hz.1.1 hw') ▸ hw)
  have hsub : ((D ∩ r ⁻¹' U) ∩ Kᶜ) ⊆ D := fun _ hz => hz.1.1
  refine ⟨D ∩ r ⁻¹' U,fun z => m (r z) + l z,
    hr.analytic.continuousOn.isOpen_inter_preimage hr.source ho,
    fun _ h => ⟨hs h,hi (hb.mapsTo h)⟩,
    (hc.comp (hr.analytic.continuousOn.mono hsub) hmap).add (hl.mono hsub),fun z hz => ?_⟩
  have hz' : z ≠ x := fun e => hz.2 (e.symm ▸ hx)
  have hn' : r z - r x ≠ 0 :=
    sub_ne_zero.mpr fun e => hz' (hr.bijective.injOn hz.1.1 (hs hx) e)
  rw [Complex.exp_add,hm _ (hmap hz),show Complex.exp (l z) = dslope r x z from he hz.1.1,
    dslope_of_ne _ hz',slope_def_field,← mul_div_assoc,div_mul_cancel₀ _ hn']
  rfl

/-- A conformal conjugacy near the filled sets identifies both
straightening parameters and the marked orbits. -/
theorem phase_compare (hr : ConformalOn r D V) (hs : K ⊆ D) (hd : IsSimplyConnected D)
    (hb : BijOn r K L) (hf : ContinuousOn f D) (hi : MapsTo f K D)
    (hc : Semiconj r f g) (hk : IsConnected K)
    (hH : Realizes f K c H) (hG : Realizes g L e G) :
    c = e ∧ ∀ z ∈ K, H z = G (r z) := by
  let J := (localMap hr).trans G.toOpenPartialHomeomorph
  have he (z) (hz : z ∈ D) : z ∈ J.source := ⟨hz,mem_univ _⟩
  have hj : Chart f K (quadraticPoly e) J := by
    obtain ⟨U,hu,hL,hg⟩ := hG.topological.conjugates
    refine ⟨?_,(D ∩ f ⁻¹' D) ∩ (D ∩ r ⁻¹' U),
      (hf.isOpen_inter_preimage hr.source hr.source).inter
        (hr.analytic.continuousOn.isOpen_inter_preimage hr.source hu),
      fun z hz => ⟨⟨hs hz,hi hz⟩,hs hz,hL (hb.mapsTo hz)⟩,
      fun z hz => he _ hz.1.1,fun z hz => he _ hz.1.2,fun z hz => ?_⟩
    · change (G ∘ r) '' K = _
      rw [image_comp,hb.image_eq]
      exact hG.hybrid.filled_image
    · change G (r (f z)) = (quadraticPoly e).eval (G (r z))
      rw [hc z,hg _ hz.2.2,eval_quadraticPoly]
  obtain ⟨x,hx⟩ := hk.nonempty
  obtain ⟨a,b,hab,heq⟩ := unique_of_anchor le_rfl (natDegree_quadraticPoly c)
    (natDegree_quadraticPoly e) hk hH.hybrid.toChart hj hH.hybrid.trace
    (conformal_trace (r:=r) (g:=G) hr hs hH.compact hb.mapsTo hG.hybrid.trace) hH.hybrid.inverseQC
    hx (hH.hybrid.positive x hx)
    (conformal_direct (r:=r) (g:=G) hr hs hd hb hx (hG.hybrid.positive _ (hb.mapsTo hx)))
  obtain ⟨he',rfl,rfl⟩ := quadratic_affine hab
  refine ⟨he',fun z hz => ?_⟩
  have h : G (r z) = 1 * H z + 0 := heq _ hz
  simpa using h.symm

end LeanLibrary.Surgery
