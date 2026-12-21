module

public import LeanLibrary.ComplexDynamics.Satellite.Iterates
public import LeanLibrary.ComplexDynamics.Satellite.Implicit
public import LeanLibrary.ComplexDynamics.Satellite.Isolation
public import LeanLibrary.ComplexDynamics.Satellite.LowerPeriods
public import LeanLibrary.ComplexDynamics.Satellite.Localization
public import LeanLibrary.ComplexDynamics.Satellite.Counting
public import LeanLibrary.ComplexDynamics.Satellite.SecondRoot
public import LeanLibrary.ComplexDynamics.Satellite.Period
public import LeanLibrary.ComplexDynamics.Satellite.Exhaustion
public import LeanLibrary.ComplexDynamics.Satellite.Cyclic
public import LeanLibrary.ComplexDynamics.Satellite.Pole
public import LeanLibrary.ComplexDynamics.Satellite.Contour
public import LeanLibrary.ComplexDynamics.Satellite.IndexGerm
public import LeanLibrary.ComplexDynamics.Satellite.ParentGerm
public import LeanLibrary.ComplexDynamics.Satellite.Cancellation
public import LeanLibrary.ComplexDynamics.Satellite.Slope
public import LeanLibrary.ComplexDynamics.Satellite.Rotation
public import LeanLibrary.ComplexDynamics.Satellite.Flip
public import LeanLibrary.ComplexDynamics.Satellite.Chart
public import LeanLibrary.ComplexDynamics.Satellite.Persistence

/-!
# Milnor's satellite multiplier formula

J. Milnor, *Periodic Orbits, External Rays and the Mandelbrot Set*, §5,
[formula (7)](https://arxiv.org/pdf/math/9905169#page=25).

This is a local statement about a holomorphic first return in a complex
parameter. The contact order q+1 and the primitive root are hypotheses.
We derive the local cycle census and the new multiplier by residues.
Global uniformization of a hyperbolic component is a separate theorem.
-/

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

variable {f : Family} {q : ℕ} {c : ℂ} {a : ℂ → ℂ} {R : ℝ}

/-- The old fixed point continues analytically. -/
theorem Collision.exists_parent (h : Collision f q c) : ∃ a, Parent f c a := by
  obtain ⟨a, ha, _⟩ := fixed_branch h.analytic h.fixed (h.primitive.ne_one h.period)
  exact ⟨a, ha⟩

theorem Collision.old_zero (h : Collision f q c) (ha : Parent f c a) :
    old f a q 0 = 1 := by
  simpa only [old, ha.value] using h.primitive.pow_eq_one

private theorem short_returns (h : Collision f q c) (ha : Parent f c a) :
    ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ), ∀ n : ℕ, 0 < n → n < q →
      (f p.1)^[n] p.2 = p.2 → p.2 = a p.1 := by
  suffices H : ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ), ∀ n ∈ Set.Ioo 0 q,
      (f p.1)^[n] p.2 = p.2 → p.2 = a p.1 from
    H.mono fun _ hp n hn hn' => hp n ⟨hn, hn'⟩
  apply (eventually_all_finite (Set.finite_Ioo 0 q)).2
  intro n hn
  have hd : deriv ((f 0)^[n]) c ≠ 1 := by
    have H : DifferentiableAt ℂ (f 0) c := h.analytic.curry_right.differentiableAt
    rw [(H.hasDerivAt.iterate c h.fixed n).deriv]
    exact h.primitive.pow_ne_one_of_pos_of_lt hn.1.ne' hn.2
  obtain ⟨b, _, hb⟩ := fixed_branch (f := fun t => (f t)^[n])
    (analytic_step h.analytic h.fixed n) ((show IsFixedPt (f 0) c from h.fixed).iterate n) hd
  exact exclude_short_return ha ⟨b, hb⟩

private theorem stays_inside (h : Collision f q c) (hR : 0 < R) :
    ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ), ∀ i ∈ Set.Iio q, (f p.1)^[i] p.2 ∈ ball c R := by
  apply (eventually_all_finite (Set.finite_Iio q)).2
  intro i _
  have hx : step f i (0, c) = c := (show IsFixedPt (f 0) c from h.fixed).iterate i
  exact (analytic_step h.analytic h.fixed i).continuousAt.eventually
    (hx.symm ▸ ball_mem_nhds c hR : ball c R ∈ 𝓝 (step f i (0, c)))

private theorem split_index {g : ℂ → ℂ} {x : ℂ}
    (hq : 1 < q) (hR : 0 < R) (hs : Slice g q c R)
    (hx : x ∈ ball c R) (hfix : g x = x) (hmove : deriv g x ^ q ≠ 1)
    (hnear : ∀ z ∈ closedBall c R, g^[q] z = z →
      (∀ n : ℕ, 0 < n → n < q → g^[n] z = z → z = x) ∧
      ∀ i ∈ Set.Iio q, g^[i] z ∈ ball c R) :
    ∃ μ, Split g q c R x μ ∧ μ ≠ 1 ∧
      totalIndex g q c R = (1 - deriv g x ^ q)⁻¹ + (q : ℂ) * (1 - μ)⁻¹ := by
  obtain ⟨b, hb, hbq, hbx⟩ := exists_other_root hq hs hx hfix hmove
  obtain ⟨hshort, hstay⟩ := hnear b (ball_subset_closedBall hb) hbq
  obtain ⟨hp, hcard, hnot, horb⟩ := cycle_card hq hfix hbq hbx hshort
  have hin : (↑(orbit g q b) : Set ℂ) ⊆ ball c R := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hstay i (Finset.mem_range.mp hi)
  have hbmem : b ∈ orbit g q b :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  let S := insert x (orbit g q b)
  have hSin : (S : Set ℂ) ⊆ ball c R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact hin hz
  have hSfix : ∀ z ∈ S, g^[q] z = z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (show IsFixedPt g z from hfix).iterate q
    · exact horb z hz
  have hSc : S.card = q + 1 := (Finset.card_insert_of_notMem hnot).trans (by rw [hcard])
  obtain ⟨hall, hsimple⟩ := all_roots_simple hs S hSc hSin hSfix
  have hcyc := cycle_multiplier hbq fun i hi z hz =>
    (hs.regular i hi z (ball_subset_closedBall (hin hz))).differentiableAt
  refine ⟨deriv (g^[q]) b, ⟨hfix, hx, fun z hz he => hsimple z ((hall z hz).mp he),
    b, hp, hin, fun z hz => (hall z hz).trans Finset.mem_insert, hcyc⟩,
    hsimple b (Finset.mem_insert_of_mem hbmem), ?_⟩
  have hG := hs.regular q le_rfl
  have hsum := integral_eq_sum hR hG S hSin (fun z hz => (hall z hz).mp)
    (fun z hz => simple_index (hG z (ball_subset_closedBall (hSin hz))) (hSfix z hz) (hsimple z hz))
  have hd : DifferentiableAt ℂ g x :=
    (hs.regular 1 hq.le x (ball_subset_closedBall hx)).differentiableAt
  rw [hsum, show S = insert x (orbit g q b) from rfl, Finset.sum_insert hnot,
    (hd.hasDerivAt.iterate x hfix q).deriv]
  congr 1
  calc
    _ = ∑ _z ∈ orbit g q b, (1 - deriv (g^[q]) b)⁻¹ :=
      Finset.sum_congr rfl fun z hz => by rw [hcyc z hz]
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- At every small parameter at which the old multiplier has moved off 1,
the other fixed points of the long return constitute a single simple cycle. -/
theorem satellite_germ (h : Collision f q c) (ha : Parent f c a) :
    ∃ (R : ℝ) (μ : ℂ → ℂ), 0 < R ∧ AnalyticAt ℂ μ 0 ∧ μ 0 = 1 ∧
      HasDerivAt μ (-(q : ℂ) * deriv (old f a q) 0) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), old f a q t ≠ 1 → Split (f t) q c R (a t) (μ t) := by
  obtain ⟨r, hw⟩ := exists_window (fun i _ => analytic_step h.analytic h.fixed i) h.order
  let J := fun t => totalIndex (f t) q c r
  let μ := resolved q (old f a q) J
  obtain ⟨hm, hz, hd⟩ := resolved_germ q (analytic_old h.analytic ha q) (analytic_index hw)
    (h.old_zero ha)
  refine ⟨r, μ, hw.pos, hm, hz, hd, ?_⟩
  have hin : ∀ᶠ t in 𝓝 0, a t ∈ ball c r :=
    ha.analytic.continuousAt.eventually (by rw [ha.value]; exact ball_mem_nhds c hw.pos)
  have hnear := localize_roots hw ((short_returns h ha).and (stays_inside h hw.pos))
  filter_upwards [eventually_slice hw h.order (regular_slices hw), hin, ha.fixed, hnear] with t hs ht hfix hloc
  intro hmove
  obtain ⟨v, hsplit, hv, he⟩ := split_index h.period hw.pos hs ht hfix hmove hloc
  have hμ : μ t = v := resolve_index (Nat.zero_lt_of_lt h.period)
    (A := old f a q) (J := J) hmove hv he
  rw [hμ]
  exact hsplit

/-- The nondegenerate case. The new cycle exists throughout a punctured
neighbourhood. No choice of a moving point of this cycle is an input. -/
theorem satellite_derivative (h : Collision f q c) (ha : Parent f c a)
    {d : ℂ} (hd : HasDerivAt (old f a q) d 0) (hne : d ≠ 0) :
    ∃ (R : ℝ) (μ : ℂ → ℂ), 0 < R ∧ AnalyticAt ℂ μ 0 ∧ μ 0 = 1 ∧
      HasDerivAt μ (-(q : ℂ) * d) 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Split (f t) q c R (a t) (μ t) := by
  obtain ⟨r, μ, hr, hm, hz, hs, hsplit⟩ := satellite_germ h ha
  rw [hd.deriv] at hs
  refine ⟨r, μ, hr, hm, hz, hs, ?_⟩
  filter_upwards [hsplit.filter_mono nhdsWithin_le_nhds, hd.eventually_ne (c := 1) hne]
    with t ht ht'
  exact ht ht'

/-- Milnor (7), in the coordinate t = λ_parent^q − 1. -/
theorem milnor_seven (h : Collision f q c) (ha : Parent f c a)
    (ht : old f a q =ᶠ[𝓝 0] fun t => 1 + t) :
    ∃ (R : ℝ) (μ : ℂ → ℂ), 0 < R ∧ AnalyticAt ℂ μ 0 ∧ μ 0 = 1 ∧
      HasDerivAt μ (-(q : ℂ)) 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Split (f t) q c R (a t) (μ t) := by
  have hd : HasDerivAt (old f a q) 1 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_add 1).congr_of_eventuallyEq ht
  simpa only [mul_one] using satellite_derivative h ha hd one_ne_zero

/-- A marked new point may be chosen discontinuously off the collision.
Only its limit, periodicity and measured multiplier are used. -/
theorem marked_derivative (h : Collision f q c) (ha : Parent f c a)
    (hmove : ∀ᶠ t in 𝓝[≠] (0 : ℂ), old f a q t ≠ 1)
    {z B : ℂ → ℂ} (hz : Tendsto z (𝓝[≠] 0) (𝓝 c)) (hB : B 0 = 1)
    (hmark : ∀ᶠ t in 𝓝[≠] (0 : ℂ), z t ≠ a t ∧
      (f t)^[q] (z t) = z t ∧ deriv ((f t)^[q]) (z t) = B t) :
    HasDerivAt B (-(q : ℂ) * deriv (old f a q) 0) 0 := by
  obtain ⟨r, μ, hr, _, hμ, hs, hsplit⟩ := satellite_germ h ha
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), B t = μ t := by
    filter_upwards [hmove, hmark, hz.eventually (ball_mem_nhds c hr),
      hsplit.filter_mono nhdsWithin_le_nhds] with t ht hm hi hsp
    obtain ⟨_, _, _, hall, hcycle⟩ := (hsp ht).cycle
    exact hm.2.2.symm.trans (hcycle _ (((hall _ (ball_subset_closedBall hi)).mp
      hm.2.1).resolve_left hm.1))
  apply hs.congr_of_eventuallyEq
  filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
  by_cases ht0 : t = 0
  · rw [ht0, hB, hμ]
  · exact ht ht0

/-- The rotation and signed chart derivatives used at a satellite attachment.
The existence of the chart and its identification with the marked data are inputs. -/
theorem signed_chart_derivatives (h : Collision f q c) (ha : Parent f c a)
    (hmove : ∀ᶠ t in 𝓝[≠] (0 : ℂ), old f a q t ≠ 1)
    {z b v : ℂ → ℂ} {m : ℤ} (hm : m.natAbs = q)
    (hz : Tendsto z (𝓝[≠] 0) (𝓝 c))
    (hmark : ∀ᶠ t in 𝓝[≠] (0 : ℂ), z t ≠ a t ∧
      (f t)^[q] (z t) = z t ∧ deriv ((f t)^[q]) (z t) = turn t)
    (hrot : old f a q =ᶠ[𝓝 0] fun t => turn ((q : ℂ) * b t))
    (hb : b =ᶠ[𝓝 0] fun t => 1 / ((m : ℂ) - v t))
    (hv : v 0 = 0) (hd : DifferentiableAt ℂ v 0) :
    HasDerivAt b (-(1 : ℂ) / (q : ℂ) ^ 2) 0 ∧ HasDerivAt v (-1) 0 := by
  have hq := Nat.zero_lt_of_lt h.period
  have hm0 : (m : ℂ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by intro hz'; simp [hz'] at hm; omega)
  have hdb : DifferentiableAt ℂ b 0 :=
    ((differentiableAt_const (1 : ℂ)).div (hd.const_sub (m : ℂ))
      (by simpa only [hv, sub_zero] using hm0)).congr_of_eventuallyEq hb
  have hB := marked_derivative h ha hmove hz (B := turn) (by simp [turn]) hmark
  have hs := rotation_slope hq hrot (h.old_zero ha) hdb EventuallyEq.rfl hB
  exact ⟨hs, chart_slope hq hm hb hv hd hs⟩

/-- An explicit nonempty test. The quadratic flip has a genuine period-two
cycle with multiplier derivative 4 in the parameter t. -/
theorem quadratic_flip :
    ∃ (R : ℝ) (μ : ℂ → ℂ), 0 < R ∧ AnalyticAt ℂ μ 0 ∧ μ 0 = 1 ∧
      HasDerivAt μ 4 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        Split (fun z => (t - 1) * z + z ^ 2) 2 0 R 0 (μ t) := by
  obtain ⟨h, ha, hd⟩ := flip_data
  convert satellite_derivative h ha hd (by norm_num) using 1
  norm_num

end LeanLibrary.Satellite
