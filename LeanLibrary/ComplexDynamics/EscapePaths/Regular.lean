module

public import LeanLibrary.ComplexDynamics.EscapePaths.Transverse

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.HornCovering

variable {F : ℂ → ℂ} {D : Set ℂ} {x y : ℝ → ℂ} {b : ℝ} {w : ℂ}

/-- Uniqueness on a connected parameter interval, for the regular part only. -/
theorem Sheet.eqOn {I : Set ℝ} (s : Sheet F D) (hc : IsPreconnected I)
    (hx : ContinuousOn x I) (hy : ContinuousOn y I) (hu : MapsTo x I D) (hv : MapsTo y I D)
    (hr : MapsTo (F ∘ x) I regular_values) (he : EqOn (F ∘ x) (F ∘ y) I)
    {a : ℝ} (ha : a ∈ I) (h : x a = y a) : EqOn x y I := by
  let G := D.indicator F
  have hh (t : ℝ) (ht : t ∈ I) : G (x t) = G (y t) := by
    unfold G
    rw [indicator_of_mem (hu ht),indicator_of_mem (hv ht)]
    exact he ht
  have hm (t : ℝ) (ht : t ∈ I) : G (x t) ∈ regular_values := by
    unfold G
    rw [indicator_of_mem (hu ht)]
    exact hr ht
  let X : I → G ⁻¹' regular_values := fun t => ⟨x t,hm _ t.property⟩
  let Y : I → G ⁻¹' regular_values := fun t => ⟨y t,show G (y t) ∈ regular_values from (hh _ t.property) ▸ hm _ t.property⟩
  have hX : Continuous X := (continuousOn_iff_continuous_domRestrict.mp hx).subtype_mk _
  have hY : Continuous Y := (continuousOn_iff_continuous_domRestrict.mp hy).subtype_mk _
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hc
  have H := (s.cover.isCoveringMap_restrictPreimage regular_values).eq_of_comp_eq
    hX hY (funext fun t => Subtype.ext (hh _ t.property)) ⟨a,ha⟩ (Subtype.ext h)
  exact fun t ht => congrArg Subtype.val (congrFun H ⟨t,ht⟩)

/-- No asymptotic loss over a regular value. -/
theorem Sheet.regular_limit (s : Sheet F D) (hw : w ∈ regular_values)
    (hx : ∀ᶠ t in 𝓝[<] b, x t ∈ D ∧ ContinuousAt x t)
    (hl : Tendsto (F ∘ x) (𝓝[<] b) (𝓝 w)) :
    ∃ z ∈ D, F z = w ∧ Tendsto x (𝓝[<] b) (𝓝 z) := by
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp values_open w hw
  obtain ⟨a,ha,hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hx.and (hl.eventually (ball_mem_nhds w hr)))
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr ha
  have hm : MapsTo (F ∘ x) (Ioo a b) (ball w r) := fun _ h => (hI h).2
  have hu : MapsTo x (Ioo a b) D := fun _ h => (hI h).1.1
  have hc : ContinuousOn x (Ioo a b) := fun _ h => (hI h).1.2.continuousWithinAt
  have hf := s.hol.continuousOn.comp hc hu
  obtain ⟨g,hg,h0,hd,he⟩ := lift_convex (g := id) isOpen_ball (convex_ball w r)
    s.cover s.cover_analytic analyticOnNhd_id (fun _ hz => hB hz) (hm ht)
    (show D.indicator F (x t) = id ((F ∘ x) t) from indicator_of_mem (hu ht) F)
  have hg' (z : ℂ) (hz : z ∈ ball w r) : F (g z) = z :=
    (indicator_of_mem (s.on_cover (hd hz)) F).symm.trans (he z hz)
  have hh := s.eqOn isPreconnected_Ioo hc (hg.continuousOn.comp hf hm)
    hu (fun _ ht => s.on_cover (hd (hm ht))) (fun _ h => hB (hm h))
    (fun _ h => (hg' _ (hm h)).symm) ht h0.symm
  have hw' := mem_ball_self (x := w) hr
  refine ⟨g w,s.on_cover (hd hw'),hg' w hw',((hg w hw').continuousAt.tendsto.comp hl).congr' ?_⟩
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).mono fun _ hz => (hh hz).symm

end LeanLibrary.EscapePaths
