module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Contact
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.CycleData
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Velocity
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.LogDerivative
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Adjoint
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Telescoping
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.PartialFraction
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.CyclicSum
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Analytic
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.PrincipalPart
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Support
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Selector
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Jacobian
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.AreaFormula
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Reflection
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Domination
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Transport
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.DiskImage
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.HolesImage
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Annulus
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Layer
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.PolarBound
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.UniformBound
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.CompactCut
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.EscapeRadius
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Exterior
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Avoidance
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Preimage
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Comparison
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.IntegralBound
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.ErrorLimit
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Inverse
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Parametrization
public import LeanLibrary.ComplexDynamics.MultiplierRegularity.NewSlope

/-!
# Regularity of nonrepelling multipliers

We use the quadratic differential argument in Buff and Tan, *The quadratic
dynatomic curves are smooth and irreducible*, §3.3, Lemmas 3.8–3.10.
The cutoff disks here have radii proportional to derivative products.
Their common scale changes by O(t²) under one iteration.

The inverse parametrization covers the satellite case of Milnor's
Lemma 4.5, and more generally multipliers with 0 < |λ| ≤ 1 and λ ≠ 1.
-/

public section
noncomputable section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

variable {c a : ℂ} {p q : ℕ} {z d u : ℕ → ℂ}

/-- L¹ contraction on compact sets avoiding the poles and their pullback. -/
theorem mass_contraction {P S : Set ℂ} {H : ℂ → ℂ}
    (hi : Invariant c P H) (hs : S ⊆ Pᶜ)
    (hc : ContinuousOn H S) (ht : IsCompact (quadraticMap c ⁻¹' S))
    (hd : ContinuousOn H (quadraticMap c ⁻¹' S)) :
    mass H S ≤ mass H (quadraticMap c ⁻¹' S) := by
  obtain ⟨hm, hinj, he, hu, hn⟩ := half_properties c S
  have ha := ht.measurableSet.inter hm
  have heq := area_formula H ha (hinj.mono inter_subset_right) he (jacobian_data c)
  rw [heq, ← mass_reflection ha hu hn (hd.norm.integrableOn_compact ht)]
  exact mass_domination hi hs hc ht hd hm

private theorem pole_set_finite (p : ℕ) (z : ℕ → ℂ) : (poles p z).Finite :=
  (Finset.range p).finite_toSet.image z

/-- Exclusion of an invariant differential with the specified double poles. -/
theorem epstein_contraction (h : Cycle c p z d) (hd : ‖d p‖ ≤ 1) (u : ℕ → ℂ) :
    ¬ Invariant c (poles p z) (form p z u) := by
  intro hi
  let H := form p z u
  let r : ℕ → ℝ := fun i => ‖d i‖
  have hr : ∀ i < p, 0 < r i := fun i hi => norm_pos_iff.mpr (h.regular i hi.le)
  have hf := pole_set_finite p z
  have ha := form_analytic p z u
  have hc : ContinuousOn H (poles p z)ᶜ := ha.continuousOn
  have hu := support_of_pole hf ha (double_pole u h.pos h.first)
  obtain ⟨R, y, hy, hn, hyR, hRy, hradius⟩ := escape_radius c hf hu
  obtain ⟨B, hb, hab, hbi, hdis, hpos⟩ := exterior_mass hf hc hy hn hyR hRy
  obtain ⟨K, hK, hk⟩ := transport_bound h
  obtain ⟨C, hC, hbound⟩ := form_bound (z := z) (r := r) (u := u) (p := p)
    (fun i hi _ _ ht ht' hw => polar_bound ht ht' (hr i hi) hw)
  let A := ∑ i ∈ Finset.range p, Real.pi * (r i)^2
  let s : ℝ → ℝ := fun t => t + K*t^2
  have hs : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc' : Continuous s := by unfold s; fun_prop
    simpa [s] using (hc'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hsmall := (layer_limit K A C).eventually (gt_mem_nhds hpos)
  have hb' := hs.eventually (outer_subset r hb hab hbi)
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := (gt_mem_nhds zero_lt_one : Iio (1:ℝ) ∈ 𝓝 0)
    |> fun h => mem_nhdsWithin_of_mem_nhds h
  obtain ⟨t, ⟨⟨ht, ht'⟩, hB⟩, hlt⟩ := (((htp.and ht1).and hb').and hsmall).exists
  have hts : t ≤ s t := le_add_of_nonneg_right (by positivity)
  have hst := ht.trans_le hts
  have hm := holes_image h hd hst (fun i hi => by
    rw [h.step i hi]
    apply disk_image (hr i hi) ht _ (hk i hi)
    rw [h.chain i hi, norm_mul])
  obtain ⟨hD, hDP, hSD⟩ := cut_data (z := z) (R := R) hr ht hts
  obtain ⟨hS, hSP, _⟩ := cut_data (z := z) (R := R) hr hst le_rfl
  obtain ⟨hT, hTD⟩ := preimage_cut hradius hm hS
  have hcontr := mass_contraction hi hSP (hc.mono hSP) hT (hc.mono (hTD.trans hDP))
  have hcmp := loss_comparison ((hc.mono hDP).norm.integrableOn_compact hD)
    hS.measurableSet hT.measurableSet hb.measurableSet hSD hTD (hB.trans hSD)
    (hdis.mono_left (preimage_mono sdiff_subset)) hcontr
  have hmss := mass_bound hD hS.measurableSet (hc.mono hDP) (hbound R t ht ht'.le)
  have harea := layer_area (z := z) (R := R) hr ht hts
    (fun i hi => annulus_area (z i) ht hts (hr i hi))
  exact (not_lt_of_ge (hcmp.trans (hmss.trans (mul_le_mul_of_nonneg_right harea
    (by positivity : 0 ≤ C / t^2))))) hlt

/-- Regularity for a marked cycle of any nonzero nonrepelling multiplier
other than one. The branch x is followed in the actual translated parameter. -/
theorem multiplier_deriv_ne_zero (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h0 : deriv ((quadraticMap c)^[p]) a ≠ 0)
    (h1 : deriv ((quadraticMap c)^[p]) a ≠ 1)
    (hd : ‖deriv ((quadraticMap c)^[p]) a‖ ≤ 1)
    {x : ℂ → ℂ} (hx : Satellite.Parent (family c p) a x) :
    deriv (multiplier c p x) 0 ≠ 0 := by
  let z := fun i : ℕ => (quadraticMap c)^[i] a
  let d := fun i : ℕ => deriv ((quadraticMap c)^[i]) a
  have h : Cycle c p z d := cycle_data hp hper h0
  obtain ⟨v, hclose, hv, hstep⟩ := orbit_velocity hx
  obtain ⟨u, hu⟩ := adjoint_exists h h1
  have hsum := adjoint_sum h.nonzero hu hclose hstep
  have hdiff := multiplier_variation hx.value h.nonzero hv
  intro heq
  rw [hdiff.deriv] at heq
  apply epstein_contraction h hd u
  apply cyclic_push h hu.1 _ (hsum.trans ((mul_eq_zero.mp heq).resolve_left h0))
  intro i hi w hw hn
  rw [h.step i hi] at hn ⊢
  exact polar_push (h.nonzero i hi) (hu.2 i hi) hw hn

private theorem analytic_multiplier {x : ℂ → ℂ}
    (hx : Satellite.Parent (family c p) a x) :
    AnalyticAt ℂ (multiplier c p x) 0 := by
  have he : multiplier c p x = Satellite.old (family c p) x 1 := by
    ext t : 1
    simp [multiplier, Satellite.old]
  rw [he]
  exact Satellite.analytic_old (analytic_family c p (0, a)) hx 1

/-- Local uniqueness in multiplier coordinates. Near (0,a) the parameter
displacement and the marked point are single-valued functions of λ.
The parameter displacement is univalent and the marked period is exact. -/
theorem local_multiplier_parameter (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h0 : deriv ((quadraticMap c)^[p]) a ≠ 0)
    (h1 : deriv ((quadraticMap c)^[p]) a ≠ 1)
    (hd : ‖deriv ((quadraticMap c)^[p]) a‖ ≤ 1) :
    let L := deriv ((quadraticMap c)^[p]) a
    ∃ (g b : ℂ → ℂ), AnalyticAt ℂ g L ∧ AnalyticAt ℂ b L ∧
      g L = 0 ∧ b L = a ∧ (∃ V ∈ 𝓝 L, InjOn g V) ∧
      (∀ᶠ l in 𝓝 L, minimalPeriod (quadraticMap (c + g l)) (b l) = p ∧
        deriv (family c p (g l)) (b l) = l) ∧
      ∀ᶠ w in 𝓝 ((0, a) : ℂ × ℂ), family c p w.1 w.2 = w.2 →
        g (deriv (family c p w.1) w.2) = w.1 ∧ b (deriv (family c p w.1) w.2) = w.2 := by
  have hval : family c p 0 = (quadraticMap c)^[p] := by simp [family]
  have hfix : family c p 0 a = a := by rw [hval, ← hper, iterate_minimalPeriod]
  obtain ⟨x, hx, hu⟩ := Satellite.fixed_branch (analytic_family c p (0,a)) hfix (by rwa [hval])
  have hreg := multiplier_deriv_ne_zero hp hper h0 h1 hd hx
  obtain ⟨g, hg⟩ := coordinate_of_regular (analytic_multiplier hx) hreg
  obtain ⟨hb, hg0, hb0, hie, huniq⟩ := parameter_graph hx hu hg
  have hl : deriv ((quadraticMap c)^[p]) a = multiplier c p x 0 := by
    rw [multiplier, hval, hx.value]
  dsimp only
  rw [hl]
  refine ⟨g, fun l => x (g l), hg.inverse, hb, hg0, hb0, hg.inverse_univalent, ?_, huniq⟩
  have hnear := hg.inverse.continuousAt.prodMk hb.continuousAt
  have ht := hnear.tendsto
  rw [show (g (multiplier c p x 0), x (g (multiplier c p x 0))) = ((0, a) : ℂ × ℂ)
    from Prod.ext hg0 hb0] at ht
  have hs := no_foreign_periods hper (fun i => (analytic_family c i (0,a)).continuousAt) p
  filter_upwards [hie, ht.eventually hs] with l he hshort
  have hcyc : IsPeriodicPt (quadraticMap (c + g l)) p (x (g l)) := he.1
  have hupp := hcyc.minimalPeriod_le hp
  have hdvd := hshort _ hupp iterate_minimalPeriod
  exact ⟨le_antisymm hupp (Nat.le_of_dvd (hcyc.minimalPeriod_pos hp) hdvd), he.2⟩

/-- At a quadratic satellite collision, both the parent multiplier and
the analytic extension of the child multiplier are local coordinates. -/
theorem satellite_coordinates (hp : 0 < p) (hq : 1 < q)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q) :
    ∃ (x μ g b : ℂ → ℂ), Satellite.Parent (family c p) a x ∧
      Coordinate (multiplier c p x) 0 g ∧ Coordinate μ 0 b ∧ μ 0 = 1 ∧
      HasDerivAt μ (-(q : ℂ) * deriv (Satellite.old (family c p) x q) 0) 0 ∧
      ∀ V ∈ 𝓝 a, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ z ∈ V,
        minimalPeriod (quadraticMap (c + t)) z = p * q ∧
        deriv ((quadraticMap (c + t))^[p * q]) z = μ t := by
  obtain ⟨x, μ, _, hx, hm, h0, hder, _, _, hcyc⟩ := quadratic_satellite hp hq hper hr
  have hq' := Nat.zero_lt_of_lt hq
  have hn := hr.ne_zero hq'.ne'
  have hd := multiplier_deriv_ne_zero hp hper hn (hr.ne_one hq)
    (hr.norm'_eq_one hq'.ne').le hx
  have ha := analytic_multiplier hx
  have hn' : multiplier c p x 0 ≠ 0 := by simpa [multiplier, family, hx.value] using hn
  have hμ := new_multiplier_regular hq' ha hn' hd hder
  obtain ⟨g, hg⟩ := coordinate_of_regular ha hd
  obtain ⟨b, hb⟩ := coordinate_of_regular hm hμ
  exact ⟨x, μ, g, b, hx, hg, hb, h0, hder, hcyc⟩

end LeanLibrary.MultiplierRegularity
