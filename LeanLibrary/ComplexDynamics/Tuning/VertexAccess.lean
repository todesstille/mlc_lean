module

public import LeanLibrary.ComplexDynamics.Tuning.CriticalCuts
public import LeanLibrary.ComplexDynamics.Tuning.BinaryPrecision

/-! Accesses at a marked periodic vertex without local connectivity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.ClosedRay LeanLibrary.RayPersistence
open LeanLibrary.FullPrimaryPortrait LeanLibrary.MovingRayTurn LeanLibrary.MilnorGeometry LeanLibrary.PhaseCoincidence
open LeanLibrary.MonotoneExpansion LeanLibrary.SatelliteNesting
open LeanLibrary.MarkedWake LeanLibrary.InvariantHalf LeanLibrary.ShortAngularOrder LeanLibrary.CircularDistance

variable {c w u v x y : ℂ} {m p : ℕ} {α β : ℝ} {U D V : Set ℂ}

namespace CriticalRay

open LeanLibrary.AccessInterval

theorem short_all (hc : c ∈ mandelbrotSet) (hn : x ≠ 0) (hu : u ∈ allAccess (seriesAt c) x) :
    ShortSet (allAccess (seriesAt c) x) := by
  obtain ⟨a,_,rfl⟩ := normalized_direction hu.1
  refine ⟨accessLifts (seriesAt c) x a,?_,lifted_spread (chosen_chart hc) hn a⟩
  intro v hv
  exact ⟨_,⟨v,hv,rfl⟩,lifted_direction ⟨chosen_chart hc,hu.1,hu.2⟩
    ⟨chosen_chart hc,hv.1,hv.2⟩ hn⟩

/-- An access fixed by the return pins down every other access.
There is no assumption of a continuous global landing map or a finite fiber. -/
theorem all_fixed (hc : c ∈ mandelbrotSet) (hp : 0 < p)
    (hx : IsPeriodicPt (quadraticMap c) p x) (hn : ∀ i, (quadraticMap c)^[i] x ≠ 0)
    (hu : u ∈ allAccess (seriesAt c) x) (hf : squareIter p u = u)
    (hv : v ∈ allAccess (seriesAt c) x) : squareIter p v = v := by
  let S := allAccess (seriesAt c) x
  have move (i : ℕ) {a : ℂ} (ha : a ∈ S) :
      squareIter i a ∈ allAccess (seriesAt c) ((quadraticMap c)^[i] x) := by
    have hr := ray_after (show RayEnd c (seriesAt c) a x from
      ⟨chosen_chart hc,ha.1,ha.2⟩) hc i
    exact ⟨hr.unit,hr.landing⟩
  have hs : MapsTo (squareIter p) S S := by
    intro a ha
    simpa only [hx.eq] using move p ha
  have ho {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hl : position u a < position u b) (i : ℕ) :
      position (squareIter i u) (squareIter i a) < position (squareIter i u) (squareIter i b) := by
    induction i with
    | zero => simpa [squareIter]
    | succ i ih =>
      simp only [square_succ]
      exact order_on_short (short_all hc (hn i) (move i hu)) (move i hu) (move i ha) (move i hb) ih
  let f := fun a => 2 * Real.pi * position u a
  have hb : ∀ a ∈ S, 0 ≤ f a ∧ f a < 2 * Real.pi := fun _ ha => radian_range hu.1 ha.1
  have he : ∀ a ∈ S, angularStep (2^p) (f a) (f (squareIter p a)) := by
    intro a ha
    simpa only [hf] using position_power hu.1 ha.1 p
  have ht := no_strict_motion (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) hp.ne') hs hb he
    (by
      intro a ha b hb' hlt
      have hh := ho ha hb' ((mul_lt_mul_iff_right₀ (show 0 < 2*Real.pi by positivity)).mp hlt) p
      rw [hf] at hh
      exact mul_lt_mul_of_pos_left hh (by positivity)) v hv
  exact position_injective hu.1 (hs hv).1 hv.1
    (mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) ht)

theorem cycle_avoids_zero (hx : IsPeriodicPt (quadraticMap c) p x) (hp : 0 < p)
    (hr : 1 < ‖deriv ((quadraticMap c)^[p]) x‖) (i : ℕ) :
    (quadraticMap c)^[i] x ≠ 0 := by
  intro he
  let k := i % p
  have hk : k < p := Nat.mod_lt _ hp
  have hz : (quadraticMap c)^[k] x = 0 := (hx.iterate_mod_apply i).trans he
  have hh : deriv ((quadraticMap c)^[p]) x = 0 := by
    have hu : (quadraticMap c)^[p] =
        (quadraticMap c)^[p-(k+1)] ∘ (quadraticMap c ∘ (quadraticMap c)^[k]) := by
      rw [← iterate_succ',← iterate_add,Nat.sub_add_cancel hk]
    have hd := differentiable_quadraticMap c
    rw [hu,deriv_comp _ ((hd.iterate _) _) ((hd.comp (hd.iterate _)) _),
      deriv_comp _ (hd _) ((hd.iterate _) _),deriv_quadraticMap,hz]
    ring
  norm_num [hh] at hr

theorem vertex_access (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
    (hu : u ∈ angularCantor α β m) (hl : landsAt c u x) :
    u ∈ ({direction α,direction β} : Set ℂ) := by
  have hx : IsPeriodicPt (quadraticMap c) (m+1) x := (trapped_cycle M.piece).fixed
  have hz := cycle_avoids_zero hx (Nat.succ_pos _) M.repels
  have ha := M.marked.gap.landing
  have he : direction α ∈ ({direction α,direction β} : Set ℂ) := by simp
  have hf := all_fixed ha.parameter (Nat.succ_pos _) hx hz
    ⟨ha.left.unit,ha.left.landing⟩ (endpoint_fixed hw he).eq ⟨cantor_unit hu,hl⟩
  have hh : u ∈ returnAngles α β m 1 := ⟨⟨cantor_unit hu, by simpa using hf⟩,hu⟩
  have hl' : α < β := by
    obtain ⟨h1,h2,h3⟩ := digit_bounds hw
    exact h1.trans (h2.trans h3)
  have hne : direction α ≠ direction β := fun e => hl'.ne
    (gap_injective (root_portrait hw).2.choose_spec.upper (left_mem_Icc.mpr hl'.le)
      (right_mem_Icc.mpr hl'.le) e)
  have hc := angular_count hw (show 0 < 1 by decide)
  rw [eq_of_subset_of_ncard_le (t := returnAngles α β m 1) (fun _ h => edges_return hw h)
    (by rw [hc,ncard_pair hne,pow_one]) (finite_of_ncard_ne_zero (by rw [hc]; simp))]
  exact hh

end CriticalRay

end LeanLibrary.Tuning
