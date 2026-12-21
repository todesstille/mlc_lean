module

public import LeanLibrary.ComplexDynamics.FatouStrip.Result
public import LeanLibrary.ComplexDynamics.PetalExtension.Regularity

/-! Turning the inverse coordinate into a Fatou petal on the original dynamical domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalExtension

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.MarkedCut LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {S : Set ℂ} {G f g j Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- The domain of the rotated input map, with no subsequent extension. -/
def source (S : Set ℂ) (a : ℂ) := (fun z => turn a * z) ⁻¹' S

theorem interior_le (B : ℝ) : FatouStrip.band B ⊆ closedStrip B :=
  fun _ hw => ⟨hw.1.le,hw.2.le⟩

theorem zero_limit (hB : 0 < B) : (0:ℂ) ∈ closure (FatouStrip.band B) := by
  have ht : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hB)] with u hu hv
  exact ⟨by rwa [ofReal_re],by rwa [ofReal_re]⟩

theorem build_petal (hB : 1 < B)
    (hd : MapsTo V (closedStrip B) S) (hf : AnalyticOnNhd ℂ f S)
    (hz : f 0 = 0) (hc : ContinuousOn V (closedStrip B))
    (ha : AnalyticOnNhd ℂ V (FatouStrip.band B)) (hi : InjOn V (closedStrip B))
    (hne : ∀ w ∈ closedStrip B, V w ≠ 0) (hm : V 1 = criticalValue)
    (ht : ∀ z ∈ closedStrip B, ∀ w ∈ closedStrip B, f (V z) = V w ↔ z+1 = w) :
    ∃ P : LeanLibrary.FatouStrip.PetalData f S,
      P.width = B ∧ P.inv = V ∧ P.region = V '' FatouStrip.band B := by
  let T := FatouStrip.band B
  let φ := invFunOn V T
  have ho : IsOpen T := (FatouStrip.band_geometry B).1
  have hin : InjOn V T := hi.mono (interior_le B)
  have he : LeftInvOn φ V T := hin.leftInvOn_invFunOn
  have hr (z : ℂ) (h : z ∈ T) : deriv V z ≠ 0 :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha _ h)).mp ⟨_,ho.mem_nhds h,hin⟩
  have h0 := show (0:ℂ) ∈ closedStrip B from ⟨by simp,by simp;linarith⟩
  have h1 := show (1:ℂ) ∈ T from ⟨by simp,by simpa using hB⟩
  have h1' := interior_le B h1
  refine ⟨⟨B,V '' T,φ,V,(hd.mono_left (interior_le B)).image_subset,hf,?_,?_,hz,?_,
    fun _ hy => invFunOn_mem hy,fun _ hy => mem_image_of_mem V hy,
    fun _ hy => invFunOn_eq hy,he,?_,⟨1,h1,hm⟩,by rw [← hm];exact he h1,?_⟩,rfl,rfl,rfl⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,h,rfl⟩
    exact regular_image (ho.mem_nhds h) (ha _ h) (hr _ h)
  · rintro ⟨z,h,hh⟩
    exact hne _ (interior_le B h) hh
  · rintro _ ⟨z,h,rfl⟩
    have hu : (id : ℂ → ℂ) =ᶠ[𝓝 z] φ ∘ V :=
      (show ∀ᶠ u in 𝓝 z, u ∈ T from ho.mem_nhds h).mono fun _ hv => (he hv).symm
    exact (analyticAt_comp_iff_of_deriv_ne_zero (ha _ h) (hr _ h)).mp (analyticAt_id.congr hu)
  · rintro _ ⟨z,h,rfl⟩ ⟨w,hw,hh⟩
    rw [← hh,he hw,he h]
    exact ((ht z (interior_le B h) w (interior_le B hw)).mp hh.symm).symm
  · exact ⟨V 0,((hc 0 h0).mono (interior_le B)).mem_closure_image
      (zero_limit (by linarith)),hd h0,((ht 0 h0 1 h1').mpr (zero_add _)).trans hm⟩

theorem twist_analytic (hf : Based f S) : AnalyticOnNhd ℂ (twist f (turn a)) (source S a) :=
  fun _ hz => (hf.analytic _ hz).comp (f := fun z => turn a * z)
    (analyticAt_const.mul analyticAt_id)

theorem twist_simple (p : Principal f S G) (a : ℂ) :
    deriv (twist f (turn a)) (G criticalValue / turn a) = 0 ∧
    deriv (deriv (twist f (turn a))) (G criticalValue / turn a) ≠ 0 := by
  let c := G criticalValue / turn a
  have hc : turn a * c = G criticalValue := mul_div_cancel₀ _ (turn_ne a)
  have ha : AnalyticAt ℂ f (turn a * c) := by rw [hc];exact p.based.analytic _ p.point
  have hu : deriv (twist f (turn a)) =ᶠ[𝓝 c] fun z => deriv f (turn a*z)*turn a := by
    have hl : ContinuousAt (fun z => turn a*z) c := by fun_prop
    filter_upwards [hl.eventually ha.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasDerivAt.comp z
      (hasDerivAt_const_mul (turn a) (x := z))).deriv
  constructor
  · change deriv (twist f (turn a)) c = 0
    rw [hu.eq_of_nhds,hc,p.critical,zero_mul]
  · change deriv (deriv (twist f (turn a))) c ≠ 0
    have hd := (ha.deriv.differentiableAt.hasDerivAt.comp c
      (hasDerivAt_const_mul (turn a) (x := c))).mul_const (turn a)
    rw [hu.deriv_eq]
    change deriv (fun z => (deriv f ∘ (fun u => turn a*u)) z * turn a) c ≠ 0
    rw [hd.deriv,hc]
    exact mul_ne_zero (mul_ne_zero p.simple (turn_ne a)) (turn_ne a)

end LeanLibrary.PetalExtension
