module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Rigidity
public import LeanLibrary.ComplexDynamics.HybridRigidity.Trace

/-! Straightening charts as germs of local homeomorphisms. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

open Polynomial
open scoped Polynomial

/-- A local chart, with the conjugacy identity only near K. No choice of
polynomial-like restriction or extension to a homeomorphism of ℂ is needed. -/
structure Chart (p : ℂ → ℂ) (K : Set ℂ) (P : ℂ[X]) (F : OpenPartialHomeomorph ℂ ℂ) : Prop where
  filled_image : F '' K = P.filledJuliaSet
  conjugates : ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ F.source ∧ MapsTo p U F.source ∧
    ∀ z ∈ U, F (p z) = P.eval (F z)

/-- Positive orientation at an anchor x, tested on an exterior collar. -/
def DirectAt (F : ℂ → ℂ) (K : Set ℂ) (x : ℂ) : Prop :=
  ∃ (U : Set ℂ) (l : ℂ → ℂ), IsOpen U ∧ K ⊆ U ∧ ContinuousOn l (U ∩ Kᶜ) ∧
    ∀ z ∈ U ∩ Kᶜ, Complex.exp (l z) = (F z - F x)/(z - x)

variable {p : ℂ → ℂ} {K : Set ℂ} {P Q : ℂ[X]} {F G : OpenPartialHomeomorph ℂ ℂ}
  {x : ℂ} {d : ℕ}

theorem Chart.domain (h : Chart p K P F) : K ⊆ F.source :=
  let ⟨_,_,hi,hs,_⟩ := h.conjugates
  hi.trans hs

theorem Chart.target (h : Chart p K P F) : P.filledJuliaSet ⊆ F.target := by
  rw [← h.filled_image]
  exact image_subset_iff.mpr fun _ hz => F.map_source (h.domain hz)

theorem Chart.inverse_mem (h : Chart p K P F) {z : ℂ} (hz : z ∈ F.target) :
    F.symm z ∈ K ↔ z ∈ P.filledJuliaSet := by
  rw [← h.filled_image,← F.injOn.mem_image_iff h.domain (F.map_target hz),F.right_inv hz]

theorem Chart.compact (h : Chart p K P F) (hp : 2 ≤ P.natDegree) : IsCompact K := by
  have he : F.symm '' P.filledJuliaSet = K := by
    rw [← h.filled_image,image_image]
    exact (show EqOn (F.symm ∘ F) id K from fun _ hz => F.left_inv (h.domain hz)).image_eq.trans
      (image_id _)
  rw [← he]
  exact (isCompact_filledJuliaSet hp).image_of_continuousOn (F.continuousOn_symm.mono h.target)

theorem Chart.connected (h : Chart p K P F) (hk : IsConnected K) :
    IsConnected P.filledJuliaSet := by
  rw [← h.filled_image]
  exact hk.image _ (F.continuousOn.mono h.domain)

theorem transition_direct (h : Chart p K P F) (hx : x ∈ K)
    (ht : DirectAt F K x) (ht' : DirectAt G K x) :
    ∃ V, IsOpen V ∧ P.filledJuliaSet ⊆ V ∧ DirectOn (G ∘ F.symm) V P.filledJuliaSet := by
  obtain ⟨U,l,hu,hu',hl,hel⟩ := ht
  obtain ⟨W,m,hw,hw',hm,hem⟩ := ht'
  let V := F.target ∩ F.symm ⁻¹' (U ∩ W)
  have he : MapsTo F.symm (V ∩ P.filledJuliaSetᶜ) ((U ∩ W) ∩ Kᶜ) :=
    fun z hz => ⟨hz.1.2,mt (h.inverse_mem hz.1.1).mp hz.2⟩
  have hc := F.continuousOn_symm.mono
    (show V ∩ P.filledJuliaSetᶜ ⊆ F.target from fun _ hz => hz.1.1)
  refine ⟨V,F.continuousOn_symm.isOpen_inter_preimage F.open_target (hu.inter hw),?_,
    F x,h.filled_image ▸ mem_image_of_mem F hx,(m ∘ F.symm) - (l ∘ F.symm),
    (hm.comp hc (he.mono_right (fun _ hz => ⟨hz.1.2,hz.2⟩))).sub
      (hl.comp hc (he.mono_right (fun _ hz => ⟨hz.1.1,hz.2⟩))),?_⟩
  · intro z hz
    have hz' := (h.inverse_mem (h.target hz)).mpr hz
    exact ⟨h.target hz,hu' hz',hw' hz'⟩
  · intro z hz
    have hz' := he hz
    have hn : F.symm z - x ≠ 0 := sub_ne_zero.mpr (fun e => hz'.2 (e.symm ▸ hx))
    simp only [Pi.sub_apply,comp_apply,Complex.exp_sub,hem _ ⟨hz'.1.2,hz'.2⟩,
      hel _ ⟨hz'.1.1,hz'.2⟩,F.right_inv hz.1.1,F.left_inv (h.domain hx)]
    exact div_div_div_cancel_right₀ hn _ _

theorem compare_charts (hF : Chart p K P F) (hG : Chart p K Q G)
    (hp : 2 ≤ P.natDegree) (ta : TraceOn K F) (tb : TraceOn K G)
    (hqc : QCOn P.filledJuliaSet F.symm) {O : Set ℂ} (ho : IsOpen O)
    (hi : P.filledJuliaSet ⊆ O) (hd : DirectOn (G ∘ F.symm) O P.filledJuliaSet) :
    HybridGerm P Q (G ∘ F.symm) := by
  have hm : MapsTo F.symm P.filledJuliaSet K := fun _ hz => (hF.inverse_mem (hF.target hz)).mpr hz
  obtain ⟨T,D,ht,hc,hw,ha,hr⟩ := transition_trace ta tb hqc (hF.compact hp)
    (isCompact_filledJuliaSet hp) hm F.open_target hF.target (fun _ hz => F.right_inv hz)
  obtain ⟨U,hu,hku,_,hpu,he⟩ := hF.conjugates
  obtain ⟨W,hw',hkw,hws,_,he'⟩ := hG.conjugates
  let V : Opens ℂ := ⟨(T : Set ℂ) ∩ O ∩ (F.target ∩ F.symm ⁻¹' (U ∩ W)),
    (T.isOpen.inter ho).inter (F.continuousOn_symm.isOpen_inter_preimage
      F.open_target (hu.inter hw'))⟩
  have hvt : V ≤ T := fun _ hz => hz.1.1
  refine ⟨V,D,⟨V.isOpen,?_,hc.mono hvt,?_,?_,?_⟩,hw.mono hvt,
    ha.mono_measure (Measure.restrict_mono hvt le_rfl),hr⟩
  · exact fun _ hz => ⟨⟨ht hz,hi hz⟩,hF.target hz,hku (hm hz),hkw (hm hz)⟩
  · intro z hz
    rw [comp_apply,← hG.filled_image,G.injOn.mem_image_iff hG.domain (hws hz.2.2.2)]
    exact hF.inverse_mem hz.2.1
  · obtain ⟨y,hy,l,hl,hel⟩ := hd
    have hs : (V : Set ℂ) ∩ P.filledJuliaSetᶜ ⊆ O ∩ P.filledJuliaSetᶜ :=
      fun _ hz => ⟨hz.1.1.2,hz.2⟩
    exact ⟨y,hy,l,hl.mono hs,fun _ hz => hel _ (hs hz)⟩
  · intro z hz
    have h := he _ hz.2.2.1
    rw [F.right_inv hz.2.1] at h
    rw [comp_apply,← h,F.left_inv (hpu hz.2.2.1),he' _ hz.2.2.2]
    rfl

end LeanLibrary.HybridRigidity
