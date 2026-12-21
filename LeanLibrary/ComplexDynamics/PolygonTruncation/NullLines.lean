module

public import LeanLibrary.ComplexDynamics.PolygonTruncation.Cover

/-! PolygonTruncation — NullLines. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PolygonTruncation

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

open LeanLibrary.TrapezoidGreen

variable {D : ℂ → ℂ} {Ω : Opens ℂ} {K : Set ℂ} {u : ℕ → ℂ → ℂ}

open LeanLibrary.TrapezoidTransport

open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon LeanLibrary.SheetRayFormula
open LeanLibrary.ModelLayers LeanLibrary.NegligibleSeams
variable {n m : ℕ}

theorem off (L : ℂ →L[ℝ] ℝ) (hz : L z = 1) (t : ℝ) : ∀ᵐ w ∂volume, L w ≠ t := by
  rw [ae_iff]
  simpa using line_null L hz t

theorem full : (⋃ n, cut n) =ᵐ[volume] polygon := by
  have hr := off reCLM (z:=1) (by simp) (1/8)
  have he := off reCLM (z:=1) (by simp) (1/16)
  have ha := off (imCLM-reCLM) (z:=I) (by simp)
  have hb := off (imCLM+reCLM) (z:=I) (by simp)
  filter_upwards [hr,he,ha 0,hb 1,ha (1/2),hb (1/2)] with w h₁ h₂ h₃ h₄ h₅ h₆
  simp only [sub_apply,add_apply,imCLM_apply,
    reCLM_apply] at h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨fun h => ?_,fun h => covered h⟩
  obtain ⟨n,h|h⟩ := mem_iUnion.mp h
  · obtain ⟨a,b,c,d⟩ := shoulder_mem.mp h
    unfold polygon height
    exact ⟨by linarith,lt_of_le_of_ne b h₁,lt_of_le_of_ne c (by intro h;apply h₃;linarith),
      lt_of_le_of_ne d (by intro h;apply h₄;linarith),Or.inl (by linarith [lt_of_le_of_ne a (Ne.symm h₂)])⟩
  · obtain ⟨a,b,c,d⟩ := cone_mem.mp h
    unfold polygon height
    refine ⟨(level_pos n).trans_le a,by linarith,by linarith,by linarith,Or.inr (abs_lt.mpr ?_)⟩
    constructor
    · by_contra ht;apply h₆;linarith
    · by_contra ht;apply h₅;linarith

theorem null_transport (ha : AnalyticOnNhd ℂ D slit) (hs : U ⊆ slit) (ht : volume U = 0) :
    volume (D '' U) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((ha.differentiableOn.mono hs).restrictScalars ℝ) ht

theorem transport (ha : AnalyticOnNhd ℂ D slit) (hs : U ⊆ slit) (ht : K ⊆ U)
    (he : U =ᵐ[volume] K) : D '' U =ᵐ[volume] D '' K := by
  have hn : volume (U \ K) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp he)
    exact fun z hz heq => hz.2 (heq.mp hz.1)
  have hh := null_transport ha (sdiff_subset.trans hs) hn
  filter_upwards [ae_iff.mpr (show volume {z | ¬ z ∉ D '' (U \ K)} = 0 by simp only [not_not];exact hh)] with z hz
  refine ⟨?_,fun h => image_mono ht h⟩
  rintro ⟨w,hw,rfl⟩
  refine ⟨w,?_,rfl⟩
  by_contra he'
  exact hz ⟨w,⟨hw,he'⟩,rfl⟩

theorem joint (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit) (n : ℕ) :
    AEDisjoint volume (D '' shoulder) (D '' cone n) := by
  have hn := null_transport ha (inter_subset_left (t:= {w : ℂ | reCLM w = 1/16}) (s:=slit))
    (measure_mono_null inter_subset_right (line_null reCLM (z:=1) (by simp) (1/16)))
  apply measure_mono_null _ hn
  rintro _ ⟨⟨v,hv,rfl⟩,⟨w,hw,he⟩⟩
  obtain rfl := hi (cone_slit n hw) (shoulder_slit hv) he
  exact ⟨_,⟨shoulder_slit hv,le_antisymm (cone_mem.mp hw).2.1 (shoulder_mem.mp hv).1⟩,rfl⟩

end LeanLibrary.PolygonTruncation
