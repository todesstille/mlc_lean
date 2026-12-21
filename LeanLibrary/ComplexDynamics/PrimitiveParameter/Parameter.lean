module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Regularity
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Orbit
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Weights
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Variation
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Telescope
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.SimplePole
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Pushforward
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Meromorphic
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Residue
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Spread
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Scale
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.UniformImage
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.UniformBound
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Loss
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Secant
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.ImplicitParameter
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Contact
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.OrderTransfer
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Jets
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Multiplier
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Tangency
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.FixedSlice
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.InverseOrder
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.ExactPeriod
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.PrimitiveGraph
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.CriticalPoint
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Shift
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.CenterMotion
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Product
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Exhaustion
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Germ
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Root
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.NormalForm
public import LeanLibrary.ComplexDynamics.PrimitiveParameter.TwoBranches

/-!
# Marked nonrepelling cycles of quadratic polynomials

Milnor, *Periodic Orbits, External Rays and the Mandelbrot Set*, Lemma 4.5.
For transversality we use the simple-pole calculation of Buff and Tan,
*The quadratic dynatomic curves are smooth and irreducible*, §3.2.
We include centers by starting at the periodic critical point. The
pushforward of its simple pole vanishes. At multiplier one we first
solve for the parameter as a function of the marked dynamical point.
-/

public section
noncomputable section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

variable {c a : ℂ} {p : ℕ} {z u : ℕ → ℂ}

/-- Simple poles only require a fixed enlargement of the cutoff disks. -/
theorem simple_contraction (h : Marking c p z) (hu : Weights p z u) :
    ¬ Invariant c (poles p z) (simpleForm p z u) := by
  intro hi
  let H := simpleForm p z u
  let r : ℕ → ℝ := fun _ => 1
  have hr : ∀ i < p, 0 < r i := fun _ _ => zero_lt_one
  have hf : (poles p z).Finite := (Finset.range p).finite_toSet.image z
  have ha := simple_analytic p z u
  have hc : ContinuousOn H (poles p z)ᶜ := ha.continuousOn
  have hsupp := support_of_residue hf ha (simple_residue h.pos h.first hu.start)
  obtain ⟨R, y, hy, hn, hyR, hRy, hradius⟩ := escape_radius c hf hsupp
  obtain ⟨B, hb, hab, hbi, hdis, hpos⟩ := exterior_mass hf hc hy hn hyR hRy
  obtain ⟨K, hK, hk⟩ := common_scale h
  obtain ⟨C, hC, hbound⟩ := simple_bound p z u
  let A := ∑ i ∈ Finset.range p, Real.pi * (r i)^2
  have hs : Tendsto (fun t => K*t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hsmall := (simple_loss K A C).eventually (gt_mem_nhds hpos)
  have hb' := hs.eventually (outer_subset r hb hab hbi)
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0)
  obtain ⟨t, ⟨⟨ht, ht'⟩, hB⟩, hlt⟩ := (((htp.and ht1).and hb').and hsmall).exists
  have hts : t ≤ K*t := le_mul_of_one_le_left ht.le hK
  have hst := ht.trans_le hts
  have hm := uniform_image h hk ht ht'.le
  obtain ⟨hD, hDP, hSD⟩ := cut_data (z := z) (R := R) hr ht hts
  obtain ⟨hS, hSP, _⟩ := cut_data (z := z) (R := R) hr hst le_rfl
  obtain ⟨hT, hTD⟩ := preimage_cut hradius hm hS
  have hcontr := mass_contraction hi hSP (hc.mono hSP) hT (hc.mono (hTD.trans hDP))
  have hcmp := loss_comparison ((hc.mono hDP).norm.integrableOn_compact hD)
    hS.measurableSet hT.measurableSet hb.measurableSet hSD hTD (hB.trans hSD)
    (hdis.mono_left (preimage_mono sdiff_subset)) hcontr
  have hmss := mass_bound hD hS.measurableSet (hc.mono hDP) (hbound R t ht)
  have harea := layer_area (z := z) (R := R) hr ht hts
    (fun i hi => annulus_area (z i) ht hts (hr i hi))
  exact (not_lt_of_ge (hcmp.trans (hmss.trans (mul_le_mul_of_nonneg_right harea
    (by positivity : 0 ≤ C / t))))) hlt

/-- Transversality at multiplier one or at a periodic critical point. -/
theorem response_ne_zero (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (ha : a = 0 ∨ deriv ((quadraticMap c)^[p]) a = 1) :
    response c p a ≠ 0 := by
  have h := make_marking hp hper ha
  obtain ⟨u, hu⟩ := weights_exist h
  obtain ⟨h0, hs⟩ := response_recurrence c a
  have ht := weight_sum h hu (v := fun i => response c i a) h0 hs
  intro he
  apply simple_contraction h hu
  apply invariance_of_vanishing_sum h hu _ (ht.trans he)
  intro i hi w hw hn
  rw [h.step i hi] at hn ⊢
  exact simple_push (hu.step i hi) hw hn

/-- The multiplier vanishes simply in the parameter at a center,
regardless of which point of the cycle is marked. -/
theorem center_deriv_ne_zero (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h0 : deriv ((quadraticMap c)^[p]) a = 0)
    {x : ℂ → ℂ} (hx : Satellite.Parent (family c p) a x) :
    deriv (multiplier c p x) 0 ≠ 0 := by
  obtain ⟨j, _, hj, hper'⟩ := critical_on_cycle hp hper h0
  obtain ⟨y, hy, heq⟩ := shift_parent hx hj
  obtain ⟨U, ha, hs, hv⟩ := parameter_secant c p
  have hn := response_ne_zero hp hper' (Or.inl rfl)
  have hd := center_motion hp hy (ha (0,0)) (by rwa [hv]) hs
  obtain ⟨H, hH, hnH, hprod⟩ := center_product hp hper' hy
  rw [heq.deriv_eq, hprod, (hy.analytic.differentiableAt.hasDerivAt.fun_mul
    hH.differentiableAt.hasDerivAt).deriv, hy.value, zero_mul, add_zero]
  exact mul_ne_zero hd hnH

/-- The noncritical inverse including the case of a superattracting cycle. -/
theorem regular_parameter (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h1 : deriv ((quadraticMap c)^[p]) a ≠ 1)
    (hd : ‖deriv ((quadraticMap c)^[p]) a‖ ≤ 1) :
    let L := deriv ((quadraticMap c)^[p]) a
    ∃ (g b : ℂ → ℂ), Parametrizes c a p L g b ∧ ∃ V ∈ 𝓝 L, InjOn g V := by
  by_cases h0 : deriv ((quadraticMap c)^[p]) a = 0
  · have hval : family c p 0 = (quadraticMap c)^[p] := by simp [family]
    have hfix : family c p 0 a = a := by rw [hval, ← hper, iterate_minimalPeriod]
    obtain ⟨x, hx, hu⟩ := Satellite.fixed_branch (analytic_family c p (0,a)) hfix (by rwa [hval])
    have hreg := center_deriv_ne_zero hp hper h0 hx
    have han : AnalyticAt ℂ (multiplier c p x) 0 := by
      have he : multiplier c p x = Satellite.old (family c p) x 1 := by
        funext t
        simp [multiplier, Satellite.old]
      rw [he]
      exact Satellite.analytic_old (analytic_family c p (0,a)) hx 1
    obtain ⟨g, hg⟩ := coordinate_of_regular han hreg
    obtain ⟨hb, hg0, hb0, hie, huniq⟩ := parameter_graph hx hu hg
    have hl : deriv ((quadraticMap c)^[p]) a = multiplier c p x 0 := by
      rw [multiplier, hval, hx.value]
    dsimp only
    rw [hl]
    refine ⟨g, fun l => x (g l), ⟨hg.inverse, hb, hg0, hb0, ?_, huniq⟩, hg.inverse_univalent⟩
    have ht := (hg.inverse.continuousAt.prodMk hb.continuousAt).tendsto
    rw [show (g (multiplier c p x 0), x (g (multiplier c p x 0))) = ((0, a) : ℂ × ℂ)
      from Prod.ext hg0 hb0] at ht
    filter_upwards [hie, ht.eventually (exact_period_near hp hper)] with l he hs
    exact ⟨hs he.1, he.2⟩
  · obtain ⟨g, b, hg, hb, hg0, hb0, hinj, he, hu⟩ :=
      local_multiplier_parameter hp hper h0 h1 hd
    exact ⟨g, b, ⟨hg, hb, hg0, hb0, he, hu⟩, hinj⟩

/-- At multiplier one the inverse parameter has a simple critical point. -/
theorem primitive_parameter (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h1 : deriv ((quadraticMap c)^[p]) a = 1) :
    ∃ (g b : ℂ → ℂ), Parametrizes c a p 1 g b ∧ analyticOrderAt g 1 = 2 ∧
      deriv g 1 = 0 ∧ deriv (deriv g) 1 ≠ 0 := by
  have hr := response_ne_zero hp hper (Or.inr h1)
  have hval : family c p 0 = (quadraticMap c)^[p] := by simp [family]
  have hfix : family c p 0 a = a := by rw [hval, ← hper, iterate_minimalPeriod]
  obtain ⟨f, hf, hv, he, hu⟩ := solve_parameter hfix hr
  obtain ⟨U, hU, hs, hU0⟩ := parameter_secant c p
  have ho := primitive_order hp hper h1
  have hfo := parameter_order hf hv he (hU (0,a)) (by rwa [hU0]) hs ho
  have hd := (order_two_jets hf hfo).1
  have han : AnalyticAt ℂ (fun z => z - family c p 0 z) a := by
    rw [hval]
    exact analyticAt_id.fun_sub (((differentiable_quadraticMap c).iterate p).analyticAt a)
  have hz := slice_slope (order_two_jets han ho).2
  let M := fun z => movingMultiplier c p (f z,z)
  have hm : AnalyticAt ℂ M a := by
    have hgraph : AnalyticAt ℂ (fun z => (f z,z)) a := hf.prod analyticAt_id
    exact (analytic_moving c p (f a,a)).comp_of_eq hgraph rfl
  have hmd : deriv M a ≠ 0 :=
    (same_tangent (analytic_moving c p (0,a)) hf hv hd).trans_ne hz
  have hmv : M a = 1 := by simp [M, hv, movingMultiplier, hval, h1]
  obtain ⟨b, hb⟩ := coordinate_of_regular hm hmd
  have hparam := primitive_graph hf hv he hu (exact_period_near hp hper) hb hmv
  have hg := inverse_order hb hmv hfo
  exact ⟨f ∘ b, b, hparam, hg, order_two_jets hparam.param hg⟩

/-- A common germ statement for every marked nonrepelling cycle.
The branch is unique by `parametrization_unique`. -/
theorem nonrepelling_parameter (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hd : ‖deriv ((quadraticMap c)^[p]) a‖ ≤ 1) :
    let L := deriv ((quadraticMap c)^[p]) a
    ∃ (g b : ℂ → ℂ), Parametrizes c a p L g b ∧
      (L = 1 → analyticOrderAt g L = 2 ∧ deriv g L = 0 ∧ deriv (deriv g) L ≠ 0) ∧
      (L ≠ 1 → ∃ V ∈ 𝓝 L, InjOn g V) := by
  dsimp only
  by_cases h1 : deriv ((quadraticMap c)^[p]) a = 1
  · rw [h1]
    obtain ⟨g, b, h, horder⟩ := primitive_parameter hp hper h1
    exact ⟨g, b, h, fun _ => horder, fun hn => False.elim (hn rfl)⟩
  · obtain ⟨g, b, h, hinj⟩ := regular_parameter hp hper h1 hd
    exact ⟨g, b, h, fun he => False.elim (h1 he), fun _ => hinj⟩

/-- Explicit and exhaustive square-root splitting of the marked orbit.
In a neighbourhood of (0,a), the fixed points of the p-return over
c + u² are exactly b(l(u)) and b(l(−u)). -/
theorem primitive_splitting (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h1 : deriv ((quadraticMap c)^[p]) a = 1) :
    ∃ (g b k l : ℂ → ℂ), Parametrizes c a p 1 g b ∧ Coordinate k 1 l ∧
      k 1 = 0 ∧ (∀ᶠ v in 𝓝 (1 : ℂ), g v = k v ^ 2) ∧
      l 0 = 1 ∧ b (l 0) = a ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), minimalPeriod (quadraticMap (c + u^2)) (b (l u)) = p ∧
        deriv (family c p (u^2)) (b (l u)) = l u) ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℂ), b (l u) ≠ b (l (-u))) ∧
      ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p (w.1^2) w.2 = w.2 ↔
        w.2 = b (l w.1) ∨ w.2 = b (l (-w.1)) := by
  obtain ⟨g, b, h, ho, _, _⟩ := primitive_parameter hp hper h1
  obtain ⟨k, hk, hk1, hkd, he⟩ := square_normal_form h.param ho (fun _ => analytic_square_root)
  obtain ⟨l, hl⟩ := coordinate_of_regular hk hkd
  obtain ⟨hl0, hb0, hb, hne⟩ := two_branches h hk1 hl he
  have hm : movingMultiplier c p (0,a) = 1 := by simp [movingMultiplier, family, h1]
  exact ⟨g, b, k, l, h, hl, hk1, he, hl0, hb0, hb, hne,
    branches_exhaust h hl he (analytic_moving c p (0,a)).continuousAt hm hb⟩

end LeanLibrary.PrimitiveParameter
