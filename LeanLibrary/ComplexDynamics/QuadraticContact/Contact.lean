module

public import LeanLibrary.ComplexDynamics.Satellite.Milnor
public import LeanLibrary.ComplexDynamics.QuadraticContact.Tangent
public import LeanLibrary.ComplexDynamics.QuadraticContact.Isolation
public import LeanLibrary.ComplexDynamics.QuadraticContact.Secant
public import LeanLibrary.ComplexDynamics.QuadraticContact.Resonance
public import LeanLibrary.ComplexDynamics.QuadraticContact.Divisibility
public import LeanLibrary.ComplexDynamics.QuadraticContact.Directions
public import LeanLibrary.ComplexDynamics.QuadraticContact.Disjoint
public import LeanLibrary.ComplexDynamics.QuadraticContact.Drift
public import LeanLibrary.ComplexDynamics.QuadraticContact.Iteration
public import LeanLibrary.ComplexDynamics.QuadraticContact.Convergence
public import LeanLibrary.ComplexDynamics.QuadraticContact.Visits
public import LeanLibrary.ComplexDynamics.QuadraticContact.Escape
public import LeanLibrary.ComplexDynamics.QuadraticContact.Capture
public import LeanLibrary.ComplexDynamics.QuadraticContact.Phase
public import LeanLibrary.ComplexDynamics.QuadraticContact.Meeting
public import LeanLibrary.ComplexDynamics.QuadraticContact.Residues
public import LeanLibrary.ComplexDynamics.QuadraticContact.Cardinality
public import LeanLibrary.ComplexDynamics.QuadraticContact.Sign
public import LeanLibrary.ComplexDynamics.QuadraticContact.Parameter
public import LeanLibrary.ComplexDynamics.QuadraticContact.ShortPeriods
public import LeanLibrary.ComplexDynamics.QuadraticContact.PhysicalPeriod
public import LeanLibrary.ComplexDynamics.QuadraticContact.Monicity
public import LeanLibrary.ComplexDynamics.QuadraticContact.Specialization
public import LeanLibrary.ComplexDynamics.QuadraticContact.PowerMap
public import LeanLibrary.ComplexDynamics.QuadraticContact.Separability
public import LeanLibrary.ComplexDynamics.QuadraticContact.RepeatedRoot
public import LeanLibrary.ComplexDynamics.QuadraticContact.Exceptional
import Mathlib.Tactic.Choose

/-!
# Exact contact for a quadratic parabolic orbit

This is the coefficient nonvanishing step in the satellite case of
[Milnor, Lemma 4.2, p. 19](https://arxiv.org/pdf/math/9905169#page=19).
We count critical visits to disjoint petals of the long return. The
conclusion includes the tangent case q = 1. No choice of a moving orbit,
parameter transversality, or global uniformization is needed for the order.
-/

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

variable {c a u : ℂ} {ν m p q : ℕ}

private theorem petal_dynamics (C : Chart c a u ν m) :
    MapsTo ((quadraticMap c)^[m]) C.petal C.petal ∧
    ∀ z ∈ C.petal, Tendsto (fun n : ℕ => (quadraticMap c)^[m * n] z) atTop (𝓝 a) := by
  have hd := fun (W : ℂ) (hW : C.R < W.re) => half_plane_drift C hW
  constructor
  · rintro _ ⟨W, hW, rfl⟩
    exact ⟨C.F W, C.coord.mapsTo hW, C.semi W hW⟩
  · rintro _ ⟨W, hW, rfl⟩
    exact petal_limit C hW fun n => iterate_chart C hd n hW

/-- Each petal receives a visit from the critical orbit. -/
theorem critical_entry (C : Chart c a u ν m) (hm : 0 < m) :
    ∃ k : ℕ, (quadraticMap c)^[k] 0 ∈ C.petal ∧ phase (quadraticMap c) a m k := by
  obtain ⟨hS, hl⟩ := petal_dynamics C
  obtain ⟨hpre, hmap⟩ := visits_invariant hm hS
  have hsub : C.petal ⊆ visits (quadraticMap c) C.petal := fun _ hz => ⟨0, hz⟩
  have hd := fun (W : ℂ) (hW : C.R < W.re) => half_plane_drift C hW
  obtain ⟨k, hk⟩ := critical_visits C hpre hmap (visits_bounded hm hl) hsub
    (fun n _ hW => iterate_chart C hd n hW)
  exact ⟨k, hk, (hl _ hk).congr fun n => (iterate_add_apply _ _ _ _).symm⟩

private theorem petal_upper (hp : 0 < p) (hq : 0 < q)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (ht : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[p * q]) a ν) :
    ν ≤ q := by
  obtain ⟨hν, h, hh, hn, he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp ht
  obtain ⟨U, hU, hdir⟩ := count_directions hν hn
  have enters : ∀ u ∈ U, ∃ k : ℕ, phase (quadraticMap c) a (p * q) k ∧
      ∃ C : Chart c a u ν (p * q), (quadraticMap c)^[k] 0 ∈ C.petal := by
    intro u hu
    obtain ⟨C⟩ := chart_exists ht hh rfl he (hdir u hu)
    obtain ⟨k, hk, hk'⟩ := critical_entry C (Nat.mul_pos hp hq)
    exact ⟨k, hk', C, hk⟩
  choose! k hk using enters
  rw [← hU]
  apply count_phases hq (fun u => k u / p)
  intro u hu v hv heq
  obtain ⟨hku, C, huC⟩ := hk u hu
  obtain ⟨hkv, D, hvD⟩ := hk v hv
  have he₁ := phase_mod_period (continuous_quadraticMap c) hku hkv
  rw [hper] at he₁
  have he₂ := time_mod_product hp hq he₁ heq
  obtain ⟨z, hz, hz'⟩ := common_visit (petal_dynamics C).1 (petal_dynamics D).1 huC hvD he₂
  exact direction_unique hν (hdir u hu) (hdir v hv) C D hz hz'

private theorem petal_lower (hq : 0 < q) (ha : (quadraticMap c)^[p] a = a)
    (hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q)
    (ht : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[p * q]) a ν) :
    q ∣ ν := by
  obtain ⟨_, h, hh, hn, he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp ht
  obtain ⟨D, hd, hs, hdg⟩ := quadratic_secant c p
  have hcont := continuous_quadraticMap c
  have hid := resonance_identity (hcont.iterate (p * q)) (hcont.iterate p)
    ht.isTangentToIdentityAt.isFixedPt.eq ha
    ((show Function.Commute (quadraticMap c) (quadraticMap c) from fun _ => rfl).iterate_iterate (p * q) p)
    hh.continuousAt he D hd hs
  rw [hdg] at hid
  exact order_divides_petals hq hr hn hid

/-- For an exact p-cycle of a quadratic with multiplier of exact order q
there are precisely q attracting petals at each point for the pq-return. -/
theorem quadratic_petal_number (hp : 0 < p) (hq : 0 < q)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q) :
    Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[p * q]) a q := by
  have ha : (quadraticMap c)^[p] a = a := by rw [← hper, iterate_minimalPeriod]
  obtain ⟨n, ht⟩ := petal_number (tangent_return ha hr)
    (quadratic_iterate_not_id c a (Nat.mul_pos hp hq))
  have he : n = q := le_antisymm (petal_upper hp hq hper ht)
    (Nat.le_of_dvd ht.pos (petal_lower hq ha hr ht))
  subst n
  exact ht

/-- The order required by the local satellite multiplier formula. -/
theorem quadratic_contact_order (hp : 0 < p) (hq : 0 < q)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q) :
    analyticOrderAt (Satellite.gap ((quadraticMap c)^[p]) q) a = ↑(q + 1) :=
  gap_order (quadratic_petal_number hp hq hper hr)

/-- Construct the full local input used by the preceding batch. -/
theorem quadratic_collision (hp : 0 < p) (hq : 1 < q)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q) :
    Satellite.Collision (family c p) q a := by
  have h0 : family c p 0 = (quadraticMap c)^[p] := by simp [family]
  refine ⟨hq, analytic_family c p (0, a), ?_, ?_, ?_⟩
  · rw [h0, ← hper, iterate_minimalPeriod]
  · rwa [h0]
  · rw [h0]
    exact quadratic_contact_order hp (Nat.zero_lt_of_lt hq) hper hr

private theorem exceptional_iff {n : ℕ} (hn : 0 < n) (x : ℂ) :
    (exceptional n).eval x ≠ 0 ↔ (specialized x n).Separable := by
  have hm := periodic_monic hn
  change Polynomial.evalRingHom x (periodicEquation n).discr ≠ 0 ↔ _
  rw [← hm.discr_map, ← specialize_equation]
  exact (hm.map (Polynomial.evalRingHom x)).discr_ne_zero_iff

/-- A fixed return has no unit multiplier (equal to 1) at any sufficiently
small nonzero displacement of the parameter. -/
theorem isolated_resonance (c : ℂ) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, (quadraticMap (c + t))^[n] z = z →
      deriv ((quadraticMap (c + t))^[n]) z ≠ 1 := by
  have hzero : (exceptional n).eval 0 ≠ 0 := by
    rw [exceptional_iff hn, specialize_zero]
    exact power_separable (lt_of_lt_of_le one_lt_two (Nat.pow_le_pow_right two_pos hn))
  have hne : exceptional n ≠ 0 := fun h => hzero (by rw [h]; simp)
  filter_upwards [avoid_root _ hne c] with t ht z hz hd
  exact unit_not_separable hz hd ((exceptional_iff hn _).mp ht)

private theorem parent_moves {x : ℂ → ℂ} (hp : 0 < p) (hq : 0 < q)
    (hx : Satellite.Parent (family c p) a x) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Satellite.old (family c p) x q t ≠ 1 := by
  filter_upwards [isolated_resonance c (Nat.mul_pos hp hq),
    hx.fixed.filter_mono nhdsWithin_le_nhds] with t ht hfix
  have hd := ((differentiable_quadraticMap (c + t)).iterate p (x t)).hasDerivAt
  have he := ht (x t)
  rw [iterate_mul, (hd.iterate (x t) hfix q).deriv] at he
  exact he ((show IsFixedPt (family c p t) (x t) from hfix).iterate q)

/-- A nearby q-cycle of the first return has exact physical period pq.
The conclusion holds inside any prescribed neighbourhood of the old point. -/
private theorem nearby_cycle {x μ : ℂ → ℂ} {R : ℝ} (hp : 0 < p)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (h : Satellite.Collision (family c p) q a)
    (hx : Satellite.Parent (family c p) a x)
    (hr : 0 < R)
    (hs : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Satellite.Split (family c p t) q a R (x t) (μ t))
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ z ∈ V,
      minimalPeriod (quadraticMap (c + t)) z = p * q ∧
      deriv ((quadraticMap (c + t))^[p * q]) z = μ t := by
  have hq := Nat.zero_lt_of_lt h.period
  obtain ⟨r, hw⟩ := Satellite.exists_window
    (fun i _ => Satellite.analytic_step h.analytic h.fixed i) h.order
  have short := no_foreign_periods hper
    (fun j => (analytic_family c j (0,a)).continuousAt) (p * q)
  have spatial : ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), w.2 ∈ ball a R ∩ V :=
    continuous_snd.continuousAt.eventually (inter_mem (ball_mem_nhds _ hr) hV)
  have hloc := Satellite.localize_roots hw (spatial.and short)
  have hin : ∀ᶠ t in 𝓝 0, x t ∈ ball a r :=
    hx.analytic.continuousAt.eventually (by rw [hx.value]; exact ball_mem_nhds _ hw.pos)
  have hsl := Satellite.eventually_slice hw h.order (Satellite.regular_slices hw)
  filter_upwards [hs, parent_moves hp hq hx, hx.fixed.filter_mono nhdsWithin_le_nhds,
    hin.filter_mono nhdsWithin_le_nhds, hloc.filter_mono nhdsWithin_le_nhds,
    hsl.filter_mono nhdsWithin_le_nhds] with t hsp ht hf hi hl hc
  obtain ⟨z, hz, hzq, hzx⟩ := Satellite.exists_other_root h.period hc hi hf ht
  obtain ⟨⟨hzR, hzV⟩, hshort⟩ := hl z (ball_subset_closedBall hz) hzq
  obtain ⟨b, hb, _, hall, hmu⟩ := hsp.cycle
  have ho := ((hall _ (ball_subset_closedBall hzR)).mp hzq).resolve_left hzx
  have hmin : minimalPeriod (family c p t) z = q := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
    exact (minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp
      (hb.symm ▸ hq : 0 < minimalPeriod (family c p t) b)) j).trans hb
  refine ⟨z, hzV, physical_period hp hq hmin hshort, ?_⟩
  rw [iterate_mul]
  exact hmu z ho

/-- The quadratic specialization of Milnor's local satellite formula.
The new multiplier is analytic at the collision even if its derivative
vanishes. No contact-order or splitting hypothesis is supplied here. -/
theorem quadratic_satellite (hp : 0 < p) (hq : 1 < q)
    (hper : minimalPeriod (quadraticMap c) a = p)
    (hr : IsPrimitiveRoot (deriv ((quadraticMap c)^[p]) a) q) :
    ∃ (x μ : ℂ → ℂ) (R : ℝ), Satellite.Parent (family c p) a x ∧
      AnalyticAt ℂ μ 0 ∧ μ 0 = 1 ∧
      HasDerivAt μ (-(q : ℂ) * deriv (Satellite.old (family c p) x q) 0) 0 ∧
      0 < R ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), Satellite.Split (family c p t) q a R (x t) (μ t)) ∧
      ∀ V ∈ 𝓝 a, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ z ∈ V,
        minimalPeriod (quadraticMap (c + t)) z = p * q ∧
        deriv ((quadraticMap (c + t))^[p * q]) z = μ t := by
  have h := quadratic_collision hp hq hper hr
  obtain ⟨x, hx⟩ := h.exists_parent
  obtain ⟨R, μ, hR, hμ, h0, hd, he⟩ := Satellite.satellite_germ h hx
  have hs := (parent_moves hp (Nat.zero_lt_of_lt hq) hx).mp
    (he.filter_mono nhdsWithin_le_nhds)
  exact ⟨x, μ, R, hx, hμ, h0, hd, hR, hs, nearby_cycle hp hper h hx hR hs⟩

end LeanLibrary.QuadraticContact
