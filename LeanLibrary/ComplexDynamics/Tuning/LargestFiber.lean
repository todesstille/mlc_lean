module

public import LeanLibrary.ComplexDynamics.Tuning.ExteriorMotion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-! Injectivity from the largest separation of two preimages. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}


/-- A nonconstant analytic germ lifts a suitable power of the target
coordinate. This includes arbitrary ramification at the starting point. -/
theorem lift_power_germ (hf : AnalyticAt ℂ f x)
    (hn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) :
    ∃ (n : ℕ) (u : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ u 0 ∧ u 0 = x ∧
      ∀ᶠ z in 𝓝 (0:ℂ), f (u z) = f x + z^n := by
  obtain ⟨n,g,hg,hne,he⟩ :=
    (hf.sub analyticAt_const (g:=fun _ => f x)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
      (fun hh => hn (hh.mono fun _ h => sub_eq_zero.mp h))
  have hp : 0 < n := by
    by_contra! h
    have hh := he.self_of_nhds
    simp [Nat.eq_zero_of_le_zero h] at hh
    exact hne hh.symm
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let a (z : ℂ) := (Complex.log (g z / g x) + Complex.log (g x)) / n
  have ha : AnalyticAt ℂ a x :=
    (((hg.div analyticAt_const hne).clog (by simp [hne])).add
      analyticAt_const).div analyticAt_const hn'
  let b (z : ℂ) := (z-x) * Complex.exp (a z)
  have hb : AnalyticAt ℂ b x := (analyticAt_id.sub analyticAt_const).mul ha.cexp
  have hb' : b x = 0 := by simp [b]
  have hd : deriv b x ≠ 0 := by
    have hh := ((hasDerivAt_id' x).sub_const x).mul ha.cexp.differentiableAt.hasDerivAt
    change deriv ((fun z => z-x) * (Complex.exp ∘ a)) x ≠ 0
    rw [hh.deriv]
    simp
  have hf' : ∀ᶠ z in 𝓝 x, f z = f x + (b z)^n := by
    filter_upwards [he,hg.continuousAt.eventually_ne hne] with z hz hz'
    change f z - f x = (z-x)^n • g z at hz
    rw [smul_eq_mul] at hz
    unfold b
    rw [mul_pow,← Complex.exp_nat_mul]
    dsimp only [a]
    rw [mul_div_cancel₀ _ hn',Complex.exp_add,Complex.exp_log (div_ne_zero hz' hne),
      Complex.exp_log hne,div_mul_cancel₀ _ hne]
    exact (sub_eq_iff_eq_add'.mp hz)
  let u := hb.hasStrictDerivAt.localInverse _ _ _ hd
  have hu : AnalyticAt ℂ u (b x) := hb.analyticAt_localInverse hd
  have hu' : u (b x) = x := (hb.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  refine ⟨n,u,hp,?_,?_,?_⟩ <;> rw [← hb']
  · exact hu
  · exact hu'
  have ht := hu.continuousAt.tendsto
  rw [hu'] at ht
  filter_upwards [ht.eventually hf',hb.hasStrictDerivAt.eventually_right_inverse hd] with z hz hz'
  exact hz.trans (by rw [show b (u z) = z from hz'])

theorem nonconstant_of_finite (hx : x ∈ interior K)
    (h : {z ∈ K | f z = f x}.Finite) : ¬ ∀ᶠ z in 𝓝 x, f z = f x := by
  intro he
  have hh := (h.sdiff (t:={x})).isClosed.isOpen_compl.eventually_mem
    (show x ∉ {z ∈ K | f z = f x} \ {x} from fun hh => hh.2 rfl)
  have hi : ∀ᶠ z in 𝓝 x, z ∈ K := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨z,⟨⟨hz,hz'⟩,hne⟩,hn⟩ := ((((hi.and he).and hh).filter_mono
    (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact hne ⟨⟨hz,hz'⟩,hn⟩

/-- Two interior germs with the same value admit a common ramified
parameter, even when both differentials vanish. -/
theorem simultaneous_lift (hx : x ∈ interior K) (hy : y ∈ interior K) (he : f x = f y)
    (hf : DifferentiableOn ℂ f (interior K)) (hn : ∀ z, {x ∈ K | f x = z}.Finite) :
    ∃ (u v : ℂ → ℂ), AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = x ∧ v 0 = y ∧
      (∀ᶠ z in 𝓝 (0:ℂ), u z ∈ K ∧ v z ∈ K ∧ f (u z) = f (v z)) ∧
      ¬ ∀ᶠ z in 𝓝 (0:ℂ), u z = x := by
  obtain ⟨n,u,hn',hu,hux,hu'⟩ := lift_power_germ
    (hf.analyticOnNhd isOpen_interior x hx) (nonconstant_of_finite hx (hn _))
  obtain ⟨m,v,hm',hv,hvy,hv'⟩ := lift_power_germ
    (hf.analyticOnNhd isOpen_interior y hy) (nonconstant_of_finite hy (hn _))
  have ht (i : ℕ) (hi : 0 < i) : Tendsto (fun z : ℂ => z^i) (𝓝 0) (𝓝 0) := by
    simpa [hi.ne'] using (tendsto_id (x:=𝓝 (0:ℂ))).pow i
  have h₁ := (ht m hm').eventually hu'
  have h₂ := (ht n hn').eventually hv'
  have ha := hu.continuousAt.tendsto
  have hb := hv.continuousAt.tendsto
  rw [hux] at ha
  rw [hvy] at hb
  refine ⟨fun z => u (z^m),fun z => v (z^n),
    hu.comp_of_eq (analyticAt_id.pow m) (zero_pow hm'.ne'),
    hv.comp_of_eq (analyticAt_id.pow n) (zero_pow hn'.ne'),by simpa [hm'.ne'],
    by simpa [hn'.ne'],?_,?_⟩
  · filter_upwards [h₁,h₂,(ha.comp (ht m hm')).eventually (mem_interior_iff_mem_nhds.mp hx),
      (hb.comp (ht n hn')).eventually (mem_interior_iff_mem_nhds.mp hy)] with z hz hz' hu hv
    exact ⟨hu,hv,by rw [hz,hz',he,← pow_mul,← pow_mul,Nat.mul_comm]⟩
  intro hc
  obtain ⟨z,⟨hz,hz'⟩,hne⟩ :=
    (((h₁.and hc).filter_mono (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  change u (z^m) = x at hz'
  rw [hz',eq_comm,add_eq_left] at hz
  exact pow_ne_zero n (pow_ne_zero m (show z ≠ 0 from hne)) hz

/-- Among all pairs in the same fiber choose one of maximal separation,
breaking ties by the norm of the first point. If distinct pairs are
interior, the maximum principle applied twice gives a contradiction. -/
theorem largest_fiber (hk : IsCompact K) (hc : ContinuousOn f K)
    (hf : DifferentiableOn ℂ f (interior K)) (hn : ∀ z, {x ∈ K | f x = z}.Finite)
    (hi : ∀ x ∈ K, ∀ y ∈ K, f x = f y → x ≠ y → x ∈ interior K) :
    InjOn f K := by
  intro a ha b hb he
  by_contra hab
  let D := {p : ℂ × ℂ | p ∈ K ×ˢ K ∧ f p.1 = f p.2}
  let l (p : ℂ × ℂ) := ‖p.1 - p.2‖
  have hl : Continuous l := (continuous_fst.sub continuous_snd).norm
  have hd : IsCompact D := (hk.prod hk).of_isClosed_subset
    ((hk.prod hk).isClosed.isClosed_eq (hc.comp continuous_fst.continuousOn (fun _ h => h.1))
      (hc.comp continuous_snd.continuousOn (fun _ h => h.2))) (fun _ h => h.1)
  have hp : (a,b) ∈ D := ⟨⟨ha,hb⟩,he⟩
  obtain ⟨p,hp',hmax⟩ := hd.exists_isMaxOn ⟨_,hp⟩ hl.continuousOn
  have hs : IsCompact {q ∈ D | l q = l p} :=
    hd.of_isClosed_subset (hd.isClosed.isClosed_eq hl.continuousOn continuousOn_const)
      (fun _ h => h.1)
  obtain ⟨⟨x,y⟩,⟨⟨⟨hx,hy⟩,heq⟩,hle⟩,hmax'⟩ :=
    hs.exists_isMaxOn ⟨p,hp',rfl⟩ continuous_fst.norm.continuousOn
  have hxy : x ≠ y := by
    have hh : 0 < l (x,y) := hle.symm ▸ (lt_of_lt_of_le
      (show 0 < l (a,b) from norm_pos_iff.mpr (sub_ne_zero.mpr hab)) (hmax hp))
    exact sub_ne_zero.mp (norm_pos_iff.mp hh)
  obtain ⟨u,v,hu,hv,hux,hvy,hpair,hne⟩ :=
    simultaneous_lift (hi x hx y hy heq hxy) (hi y hy x hx heq.symm hxy.symm) heq hf hn
  have hm : IsLocalMax (norm ∘ (u-v)) 0 := by
    filter_upwards [hpair] with z hz
    change l (u z,v z) ≤ l (u 0,v 0)
    rw [hux,hvy,hle]
    exact hmax (show (u z,v z) ∈ D from ⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩)
  have hconst := Complex.eventually_eq_of_isLocalMax_norm
    ((hu.sub hv).eventually_analyticAt.mono fun _ h => h.differentiableAt) hm
  have hm' : IsLocalMax (norm ∘ u) 0 := by
    filter_upwards [hpair,hconst] with z hz hh
    change ‖u z‖ ≤ ‖u 0‖
    rw [hux]
    apply hmax' (a:=(u z,v z))
    refine ⟨⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩,?_⟩
    change ‖(u-v) z‖ = l p
    rw [hh,Pi.sub_apply,hux,hvy]
    exact hle
  apply hne
  rw [← hux]
  exact Complex.eventually_eq_of_isLocalMax_norm
    (hu.eventually_analyticAt.mono fun _ h => h.differentiableAt) hm'

end Variation

end LeanLibrary.Tuning
